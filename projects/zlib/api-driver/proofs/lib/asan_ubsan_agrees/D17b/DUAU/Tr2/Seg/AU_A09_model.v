(*                      (             ): the LIBRARY LEMMAS of row AU_A09, part 2: the model side. Tree path
   D17b/DUAU/Tr2/Seg/AU_A09_model.v.
   - [lr_def_unusedA]: at LibRepA.librepA, a K_DEF slot whose n has DEF_USED clear holds a stream at INIT or GZIP (the AU form of
     the plain-root DP/Tr2/Sites/LibRepDef_r2.LR_DEF_UNUSED_stmt, proved here from librepAx's ZtInvU.ztinv as DU
     Tr2/Sites/LibRepDef_r2_proof.LR_DEF_UNUSED_ok does at librepP): the deflatePrime site's status premise on the no-reset path.
   - the note's line: the format AddrAU.d___str__51 is Printf_zfmts.ZF_def_prime_bits (PenvA's table, by computation); the line
     is DU/Sp/A9_zlines.zline_def_prime's; its length and bytes (AU_A21_lib's sdecZ / udecZ lengths).
   - the arm's small arithmetic: bits = b mod 18 (my U_A09_proof.bits18_9,    ), the rc flag (U_A09_proof.rc_ok9,    ), snez of a
     32-bit rc as the AU stepper renders it. *)
From Stdlib Require Import Strings.String.   (* first: List's names (length, ...) below win *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A9_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_lib.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA zt zobj).
Module LRA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.
Module DST := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.
Module PM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.

(** LR_DEF_UNUSED at librepA (DU LibRepDef_r2_proof.LR_DEF_UNUSED_ok's route over librepAx) *)
Lemma lr_def_unusedA : forall {rc : runConstT} srep_defA srep_infA trepA tfpA (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem)
    (d : DS) ps LA LBL (slot : N) z ds n,
  LRA.librepA srep_defA srep_infA trepA tfpA m d ps LA LBL -> (slot < 16)%N ->
  nthN slot (DST.d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} ->
  Z.land n DEF_USED = 0 -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE.
Proof.
  intros rc srep_defA srep_infA trepA tfpA m d ps LA LBL slot z ds n [HA LX] SLT NTH NU.
  pose proof LX as (_ & _ & _ & _ & _ & _ & H16 & _ & _ & ZI & _).
  rewrite nthN_nth in NTH.
  assert (HIN : In (nth (N.to_nat slot) (DST.d_h d) h_empty) (DST.d_h d)) by (apply nth_In; lia).
  pose proof ZI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DH).
  pose proof (DH _ z ds HIN ltac:(rewrite NTH; reflexivity)) as (_ & _ & DU).
  rewrite NTH in DU. cbn [h_n] in DU. exact (DU NU).
Qed.

(** the note's format: PenvA's row at AddrAU.d___str__51 (the pin's bytes + NUL) is Printf_zfmts.ZF_def_prime_bits *)
Lemma fmt_static_dprimeA :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.fmt_staticA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__51
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_prime_bits = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fp_calls_dprimeA : forall bits value rc pend pbits,
  PM.fp_calls (length OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_prime_bits)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_prime_bits
    [PM.PA_i bits; PM.PA_i value; PM.PA_i rc; PM.PA_u pend; PM.PA_i pbits] = [].
Proof. intros. vm_compute. reflexivity. Qed.

(** the model's note line (ZArmsGen.op_def_prime) *)
Definition dprime_lineA (bits value rc pend pbits : Z) : list Z :=
  s"def_prime bits=" ++ sdecZ bits ++ s" val=" ++ sdecZ value ++ s" rc=" ++ sdecZ rc ++ s" pend=" ++ udecZ pend
  ++ s" pbits=" ++ sdecZ pbits ++ nl.

Lemma dprime_lineA_renders : forall bits value rc pend pbits,
  -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 -> -2^31 <= rc < 2^31 -> 0 <= pend < 2^32 -> -2^31 <= pbits < 2^31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines.renders OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_prime_bits
    [PM.PA_i bits; PM.PA_i value; PM.PA_i rc; PM.PA_u pend; PM.PA_i pbits] (dprime_lineA bits value rc pend pbits).
Proof. intros. unfold dprime_lineA, nl. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A9_zlines.zline_def_prime; assumption. Qed.

Lemma dprime_lineA_len : forall bits value rc pend pbits, 1 <= zlength (dprime_lineA bits value rc pend pbits) <= 239.
Proof.
  intros. unfold dprime_lineA, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.sdecZ_lengthA bits) as L1.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.sdecZ_lengthA value) as L2.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.sdecZ_lengthA rc) as L3.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.udecZ_lengthA pend) as L4.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.sdecZ_lengthA pbits) as L5.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ bits). generalize dependent (sdecZ value). generalize dependent (sdecZ rc).
  generalize dependent (udecZ pend). generalize dependent (sdecZ pbits). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma dprime_lineA_bytes : forall bits value rc pend pbits, Forall (fun ch => 0 <= ch < 256) (dprime_lineA bits value rc pend pbits).
Proof.
  intros. unfold dprime_lineA, nl.
  repeat first [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok_sdecZ| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok_udecZ
               | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok_s| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok_nil
               | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok_app| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok_cons; [lia|]].
Qed.

(** bits = b mod 18 (U_A09_proof.bits18_9,    ) *)
Lemma bits18_9A : forall b, 0 <= b < 256 -> b mod 18 = Z.of_N (Z.to_N b mod 18).
Proof. intros b Hb. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.

(** the arm's rc flag is the model's rc_okZ (U_A09_proof.rc_ok9,    ) *)
Lemma rc_ok9A : forall r, (if r =? 0 then 0 else 1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ r.
Proof. intros r. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. destruct (r =? 0); reflexivity. Qed.

(** [snez s4,s5] of a 32-bit rc as the AU stepper leaves it *)
Lemma snez_rcA : forall rc, -2^31 <= rc < 2^31 ->
  Z.b2z (0 <? bv_unsigned (Z_to_bv 64 rc)) = (if rc =? 0 then 0 else 1).
Proof.
  intros rc R. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
  destruct (Z.eqb_spec rc 0) as [->|NE]; [reflexivity|].
  assert (P : 0 < rc mod 18446744073709551616) by (clear - R NE; Z.div_mod_to_equations; lia).
  destruct (Z.ltb_spec 0 (rc mod 18446744073709551616)); [reflexivity| lia].
Qed.
