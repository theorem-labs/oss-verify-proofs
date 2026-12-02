(*                      (                      phase 2,                    /       ; api r2         , ASan+UBSan pin         ,
   lps         ): D17b/DUAU/Tr2/AsanW/F_pop_argL.v =               r10 (                         , TOOLS         ; its output is byte-identical to
   r9's) of the placed DUA r2 text                                 (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA -> AddrAU,
   DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked against the AU image. The ASan headers follow. *)
(*                        (                    ,                C3; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/AsanW/F_pop_argL.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/AsanW/F_pop_argL.v (0 replay
   lines), unchanged but for one speed split (    ): the 64-bit types' case (ULLONG / LONG / ULONG / LLONG) ran one walk chain
   on all four goals in one sentence (4.48 s u at load 115); it is now one sentence per goal. Its one literal is a function
   entry (AddrA name). Same names. *)
(* reloc14 6d34de574ee5260f68b7bd47a290e412 *)
(* mmap-port ((d), printf on ASan; the DSL M1b twin of                ): musl's pop_arg on the dsl ASan image in the
   footprint form, with the 64-bit argument types of %ld / %lu (ULLONG 12, LONG 13, ULONG 14, LLONG 19) beside AsanW/F_pop_arg's
   PTR / INT / UINT / DBL. The four take the same [ld] arm as PTR through their own jump-table entries. va_area, va_read8 /
   va_read4 and the T_* codes are AsanW/F_pop_arg's (exported); pop_arg_lo / pop_arg_post / pop_arg_spec are re-stated
   here with the 64-bit case and shadow F_pop_arg's for an importer. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_extenddftf2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Export F_pop_arg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition T_ULLONG := 12%Z. Definition T_LONG := 13%Z. Definition T_ULONG := 14%Z. Definition T_LLONG := 19%Z.
Definition is_ty64 (ty : Z) : bool := ((ty =? T_ULLONG) || (ty =? T_LONG) || (ty =? T_ULONG) || (ty =? T_LLONG))%Z.

Section CANSEC1. Context {rc : runConstT}.
(** the value pop_arg leaves in the 16-byte union (lo, hi words) *)
Definition pop_arg_lo (ty : Z) (slot : word) : word :=
  if (ty =? T_PTR)%Z then slot
  else if is_ty64 ty then slot
  else if (ty =? T_INT)%Z then sx32 slot
  else if (ty =? T_UINT)%Z then zx32 slot
  else Z_to_bv 64 (lo64 (f128_of_d (bv_unsigned slot))).
Definition pop_arg_hi (ty : Z) (slot y : word) : word :=
  if (ty =? T_DBL)%Z then Z_to_bv 64 (hi64 (f128_of_d (bv_unsigned slot))) else y.

Definition pop_arg_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (ARG AP VA : Z) (slots : list word) (i ty : Z) (slot y : word) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Ft m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             Ft (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (AP, AP + 8); (ARG, ARG + 16)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' (bv_unsigned sp - 16) (bv_unsigned sp)
    /\ rw_cells asegs m' AP [C8 (Z_to_bv 64 (VA + 8 * (i + 1)))]
    /\ rw_cells asegs m' ARG [C8 (pop_arg_lo ty slot); C8 (pop_arg_hi ty slot y)]
    /\ va_area m' VA slots
    /\ (forall k : reg, bv_unsigned k <> 10%Z -> reg_get Ft k = reg_get F k).
End CANSEC1.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** resolve a branch whose condition is closed (both operands literals) *)
Ltac if_lit :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let v := eval vm_compute in c in change c with v; cbv iota
  end.

Section CANSEC2. Context {rc : runConstT}.
Lemma pop_arg_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte)
    (VA : Z) (slots : list word) (i ty : Z) (slot x y : word),
  rw_cells asegs m (bv_unsigned a2) [C8 (Z_to_bv 64 (VA + 8 * i))] ->
  va_area m VA slots -> nth_error slots (Z.to_nat i) = Some slot -> (0 <= i)%Z ->
  rw_cells asegs m (bv_unsigned a0) [C8 x; C8 y] ->
  stk asegs m (bv_unsigned sp - 16) (bv_unsigned sp) ->
  mem_inv asegs m ->
  a1 = Z_to_bv 64 ty -> (ty = T_PTR \/ ty = T_INT \/ ty = T_UINT \/ ty = T_DBL \/ ty = T_ULLONG \/ ty = T_LONG \/ ty = T_ULONG \/ ty = T_LLONG) ->
  (16 <= bv_unsigned sp)%Z ->
  (bv_unsigned sp <= bv_unsigned a2)%Z -> (bv_unsigned sp <= bv_unsigned a0)%Z ->
  (bv_unsigned a2 + 8 <= bv_unsigned a0 \/ bv_unsigned a0 + 16 <= bv_unsigned a2)%Z ->
  (VA + 8 * Z.of_nat (length slots) <= bv_unsigned sp - 16 \/ bv_unsigned sp <= VA)%Z ->
  (VA + 8 * Z.of_nat (length slots) <= bv_unsigned a2 \/ bv_unsigned a2 + 8 <= VA)%Z ->
  (VA + 8 * Z.of_nat (length slots) <= bv_unsigned a0 \/ bv_unsigned a0 + 16 <= VA)%Z ->
  rng_aimg RNG -> rng RNG (bv_unsigned sp - 16) 16 -> rng RNG (bv_unsigned a2) 8 -> rng RNG (bv_unsigned a0) 16 ->
  rng RNG VA (8 * Z.of_nat (length slots)) ->
  evtF asegs RNG (pop_arg_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (bv_unsigned a0) (bv_unsigned a2) VA slots i ty slot y m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f_pop_arg) fc None m (seg_rom asegs)).
Proof.
  intros until y. intros APC VAA NTH Hi ARGC ST MI -> TY SPLO A2 A0 SEP1 SEP2 SEP3 SEP4 RIMG RFR RAP RARG RVA.
  pose_word_ranges.
  pose proof (va_area_bound _ _ _ VAA) as VB. unfold va_area in VAA.
  assert (IL : (Z.to_nat i < length slots)%nat) by (apply nth_error_Some; rewrite NTH; discriminate).
  set (AP := bv_unsigned a2) in *. replace a2 with (Z_to_bv 64 AP) by (unfold AP; rewrite Z_to_bv_bv_unsigned; reflexivity).
  set (ARG := bv_unsigned a0) in *. replace a0 with (Z_to_bv 64 ARG) by (unfold ARG; rewrite Z_to_bv_bv_unsigned; reflexivity).
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (AP, AP + 8); (ARG, ARG + 16)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  destruct TY as [-> | [-> | [-> | [-> | TY64]]]]; unfold T_PTR, T_INT, T_UINT, T_DBL.
  5:{ (* ULLONG 12 / LONG 13 / ULONG 14 / LLONG 19: the same [ld] arm as PTR, through their own jump-table entries *)
    destruct TY64 as [-> | [-> | [-> | ->]]]; unfold T_ULLONG, T_LONG, T_ULONG, T_LLONG.
    (* r2 speed split (    ): the 11-15 text ran this chain on all four cases in one sentence (4.5 s u); one sentence per
       case, each closing its goal *)
    1: (zstep; zstep; zstep; if_lit; do 7 zstep;
     zstep; zstep; zstep;
     lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => pose proof (va_read8 mc VA slots i slot _ VAA NTH Hi eq_refl) as RD end;
     zstep; clear RD; zstep; zstep;
     replace (VA + 8 * i + 8)%Z with (VA + 8 * (i + 1))%Z in APC by lia;
     finish; intros k Hk; reflexivity).
    1: (zstep; zstep; zstep; if_lit; do 7 zstep;
     zstep; zstep; zstep;
     lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => pose proof (va_read8 mc VA slots i slot _ VAA NTH Hi eq_refl) as RD end;
     zstep; clear RD; zstep; zstep;
     replace (VA + 8 * i + 8)%Z with (VA + 8 * (i + 1))%Z in APC by lia;
     finish; intros k Hk; reflexivity).
    1: (zstep; zstep; zstep; if_lit; do 7 zstep;
     zstep; zstep; zstep;
     lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => pose proof (va_read8 mc VA slots i slot _ VAA NTH Hi eq_refl) as RD end;
     zstep; clear RD; zstep; zstep;
     replace (VA + 8 * i + 8)%Z with (VA + 8 * (i + 1))%Z in APC by lia;
     finish; intros k Hk; reflexivity).
    1: (zstep; zstep; zstep; if_lit; do 7 zstep;
     zstep; zstep; zstep;
     lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => pose proof (va_read8 mc VA slots i slot _ VAA NTH Hi eq_refl) as RD end;
     zstep; clear RD; zstep; zstep;
     replace (VA + 8 * i + 8)%Z with (VA + 8 * (i + 1))%Z in APC by lia;
     finish; intros k Hk; reflexivity). }
  - (* PTR *)
    zstep. zstep. zstep. if_lit. do 7 zstep.
    zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => pose proof (va_read8 mc VA slots i slot _ VAA NTH Hi eq_refl) as RD end.
    zstep. clear RD. zstep. zstep.
    replace (VA + 8 * i + 8)%Z with (VA + 8 * (i + 1))%Z in APC by lia.
    finish. { intros k Hk. reflexivity. }
  - (* INT *)
    zstep. zstep. zstep. if_lit. do 7 zstep.
    zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => pose proof (va_read4 mc VA slots i slot _ VAA NTH Hi eq_refl) as RD end.
    zstep. clear RD. zstep. zstep.
    replace (VA + 8 * i + 8)%Z with (VA + 8 * (i + 1))%Z in APC by lia.
    finish. { intros k Hk. reflexivity. }
  - (* UINT *)
    zstep. zstep. zstep. if_lit. do 7 zstep.
    zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => pose proof (va_read4 mc VA slots i slot _ VAA NTH Hi eq_refl) as RD end.
    zstep. clear RD. zstep. zstep.
    replace (VA + 8 * i + 8)%Z with (VA + 8 * (i + 1))%Z in APC by lia.
    finish. { intros k Hk. reflexivity. }
  - (* DBL *)
    zstep. zstep. zstep. if_lit. do 7 zstep.
    carve_frame 16%nat ST.
    zstep. zstep. zstep.
    zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => pose proof (va_read8 mc VA slots i slot _ VAA NTH Hi eq_refl) as RD end.
    zstep. clear RD. zstep.
    zstep. call extenddftf2_spec. 1:{ exact MI. }
    rewrite freg_get_same by reflexivity.
    zstep. zstep. zstep. zstep. zstep. zstep.
    replace (VA + 8 * i + 8)%Z with (VA + 8 * (i + 1))%Z in APC by lia.
    release_frame FR ST (bv_unsigned sp).
    finish.
    { intros k Hk. apply freg_get_other. unfold bv_eqb. apply Z.eqb_neq. change (bv_unsigned 10) with 10%Z. lia. }
Qed.
End CANSEC2.
