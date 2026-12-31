"""Typed logarithm statements emitted by the family statement generator."""
from functools import cache
import importlib.util

from rubi_extension_forms import RecordForm, TypedRecord

from rubi_extension_logarithm_charts import conditional_form as quadratic_form
from rubi_extension_logarithm_extra_charts import conditional_form as other_chart_form

SECTIONS = ('3.4.m', '3.5.m', '3.6.m')
NAMESPACE = 'OSR.RubiExtension.Logarithms'


@cache
def reader(root):
    path = root / 'rubi-extension/logarithms/check_translation.py'
    if not path.is_file():
        raise ValueError(f'missing logarithm statement generator: {path}')
    spec = importlib.util.spec_from_file_location('extension_logarithms', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.expected_signature


def translated(root, rule, data, domain):
    expected = reader(root)(rule.id, data, domain)
    if expected is None:
        return None
    base = f'{NAMESPACE}.{rule.name}'
    return TypedRecord(NAMESPACE, *expected, base, base + '.heads')


def conditional_form(rule):
    return quadratic_form(rule) or other_chart_form(rule)


FORM = RecordForm(typed=translated, conditional=conditional_form)
