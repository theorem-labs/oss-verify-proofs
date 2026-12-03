(** * ZL2W.UA_rt_sd_sxrn — two adjacent ranges of b5's remainder give their union (          ,           ,   
             s4: the c6 branches with b5 mod 16 / 14 / 12 come in three or four pieces; casePFWR_to_casePFW of
      UA_rt_sd_sxr closes the first piece against the join of the rest). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA2 UA_rt_settings_decode UA_rt_sd_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require U_rt_settings_decode UA_run_end UU_rt_cur U_run_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import UA_rt_sd_sx UA_rt_sd_sxr.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma casePFWR_join : forall k j fk wk x1 x2 x3, (6 <= k)%nat ->
  rta_sd_casePFWR k j fk wk x1 x2 -> rta_sd_casePFWR k j fk wk x2 x3 -> rta_sd_casePFWR k j fk wk x1 x3.
Proof.
  intros k j fk wk x1 x2 x3 Hk6 H0 H1. unfold rta_sd_casePFWR in H0, H1 |- *. intros until junk.
  intros Hk HS HF HW HR.
  assert (HB : exists b5, nth_error bs 5 = Some b5).
  { destruct bs as [|? [|? [|? [|? [|? [|b5 ?]]]]]]; cbn [length] in Hk; try lia. exists b5. reflexivity. }
  destruct HB as [b5 HB].
  pose proof (HR b5 HB) as HR5. unfold sd_hide in HR5.
  destruct (Z_lt_ge_dec (bv_unsigned b5 mod rm_k fk wk) x2) as [L|L].
  - eapply H0; [ exact Hk | exact HS | exact HF | exact HW
               | intros b Hb; rewrite HB in Hb; injection Hb as <-; unfold sd_hide; lia | .. ]; eassumption.
  - eapply H1; [ exact Hk | exact HS | exact HF | exact HW
               | intros b Hb; rewrite HB in Hb; injection Hb as <-; unfold sd_hide; lia | .. ]; eassumption.
Qed.
