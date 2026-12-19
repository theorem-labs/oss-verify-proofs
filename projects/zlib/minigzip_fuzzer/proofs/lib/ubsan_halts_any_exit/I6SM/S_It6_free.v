(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk ShapeAlg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import
  ZIface InflateState Inftrees InftreesCoverage ItableModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.IK Require Import TSet. From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.IK Require Import ZArr. From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.IK Require Import ZCall. From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.IK Require Import ZCallL. From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.IK Require Import ZRd. From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.IK Require Import ZRom. From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.IK Require Import ZSysLite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.IK Require Import ZTac ZMem ZCall ZCallL ZArr ZArr4. From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.IK6M Require Import IDefs ISpecs ITac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.I6SM Require Import S_It0 S_It1_free S_It3_free.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.

(*         efl cut: a copy of the image-free definitions of I6S/S_It6.v that the dsl side uses, so it can import them without the efl image. *)

Section FXG.
Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.
Section S7IT6.
Variables (ty : codetype) (lf : Z -> Z) (lens_ofs codes nx bits : Z) (cf wf : Z -> Z) (p pb sp ret vgp vtp zc : Z).
Hypothesis C : itc ty lf lens_ofs codes nx bits cf wf p pb sp ret 192 zc.
#[local] Abbreviation mx := (mxA lf lens_ofs codes).
#[local] Abbreviation SP := (spure lf lens_ofs codes nx bits wf).
#[local] Abbreviation st0 := (itm_st0 (mnA lf lens_ofs codes) nx (rootA lf lens_ofs codes bits) (cntA lf lens_ofs codes) (tblA cf) (work1A lf lens_ofs codes wf)).
Lemma ne_pow : forall k, 1 <= k <= 15 ->
  it_not_enough ty (itm_used k) = match ty with CODES => false | _ => negb (k <=? 9) end.
Proof.
  intros k Hk. rewrite itm_used_pow2 by lia_std. unfold it_not_enough, ENOUGH_LENS, ENOUGH_DISTS.
  assert (E : forall b : bool, (if b then true else false) = b) by (destruct b; reflexivity).
  destruct ty; [reflexivity| |].
  - destruct (Z.leb_spec k 9); cbn [negb].
    + apply Z.ltb_ge. assert (2 ^ k <= 2 ^ 9) by (apply Z.pow_le_mono_r; lia_std). change (2 ^ 9) with 512 in *. lia_std.
    + apply Z.ltb_lt. assert (2 ^ 10 <= 2 ^ k) by (apply Z.pow_le_mono_r; lia_std). change (2 ^ 10) with 1024 in *. lia_std.
  - destruct (Z.leb_spec k 9); cbn [negb].
    + apply Z.ltb_ge. assert (2 ^ k <= 2 ^ 9) by (apply Z.pow_le_mono_r; lia_std). change (2 ^ 9) with 512 in *. lia_std.
    + apply Z.ltb_lt. assert (2 ^ 10 <= 2 ^ k) by (apply Z.pow_le_mono_r; lia_std). change (2 ^ 10) with 1024 in *. lia_std.
Qed.
Lemma spure_st0 : 1 <= mx -> SP st0.
Proof.
  intros Hmx. pose proof C as C'. open_itc C'. unfold spure. cbn [t_work t_low t_drop t_next t_count t_tbl itm_st0]. split_conj.
  - reflexivity.
  - unfold ZSEP. left. reflexivity.
  - unfold ZSEP. left. reflexivity.
  - lia_std.
  - lia_std.
  - intros j Hj. pose proof (cA_range _ _ _ _ _ _ _ _ _ _ _ _ _ C j). lia_std.
  - intros j Hj. rewrite tblA_get. apply Hcf. exact Hj.
  - rewrite cntA_eq. apply cntK_len.
  - unfold tblA. apply arr_len_init.
Qed.
Definition rsT : list (Z * Z) := [(p + 1368, 5776); (p + 144, 8); (pb, 4)].
End S7IT6.
End FXG.
