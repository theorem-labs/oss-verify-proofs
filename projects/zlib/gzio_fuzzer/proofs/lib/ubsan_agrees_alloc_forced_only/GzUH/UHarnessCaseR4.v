(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzOpenKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require Import UHarnessDefs UHarnessKit UHarnessCaseR2 UHarnessCaseR3.
Import ITree.Exc.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** Step (refuting branches on literals) until the pc is the literal [pc]. *)
Ltac run_until pc :=
  repeat lazymatch goal with
  | |- evt _ _ (MS _ _ (Z_to_bv 64 pc) _ _ _ _) => fail
  | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => br_lit
  | _ => step
  end.

(** Step to the next branch. *)
Ltac run_to_br :=
  repeat lazymatch goal with
  | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => fail
  | _ => step
  end.

(** Free stack takes a store. *)
Lemma stk_store_ok : forall m lo hi A, stk usegs m lo hi -> lo <= A -> A + 8 <= hi ->
  store_ok usegs m (wa A) 8 = true.
Proof.
  intros m lo hi A (H1 & H2 & H) HA HB.
  replace A with (lo + (A - lo)) by lia.
  apply (wr_at_store_ok usegs m lo (hi - lo) (A - lo) 8); [| lia | cbn; lia].
  split; [lia|]. split; [lia|]. intros i Hi. destruct (H (lo + i) ltac:(lia)) as [Hw _]. exact Hw.
Qed.

(** The loop at 0x1719c (sp -= 4096; sd zero, 0(sp); while a0 < sp): from the [i]-th page, it leaves at 0x171a8
    within [S n] more pages once the target [T] (a0) is at most that deep, each page's store in the free stack. *)
Lemma probe_loop : forall (n i : nat) (P : machine_state -> Prop) (m0 m : mem) (lo S0 T : Z)
    (ra gp tp t0 t1 t2 s0v s1v a1 a2 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  0 <= lo -> S0 < 2 ^ 63 -> lo <= S0 - 4096 * Z.of_nat (i + S n) -> S0 - 4096 * Z.of_nat (i + S n) <= T ->
  T <= S0 - 4096 * Z.of_nat i ->
  stk usegs m lo S0 -> mem_inv usegs m -> munch [(lo, S0)] m0 m -> wmono usegs m0 m ->
  (forall (i' : nat) (m' : mem), (i < i')%nat -> S0 - 4096 * Z.of_nat i' <= T -> lo <= S0 - 4096 * Z.of_nat i' ->
     stk usegs m' lo S0 -> mem_inv usegs m' -> munch [(lo, S0)] m0 m' -> wmono usegs m0 m' ->
     evt usegs P (MS (mkR ra (wz (S0 - 4096 * Z.of_nat i')) gp tp t0 t1 t2 s0v s1v (wz T) a1 a2 (wz 4096) a4 a5 a6
                          a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                     F (wz 0x1729c) fc None m' (seg_rom usegs))) ->
  evt usegs P (MS (mkR ra (wz (S0 - 4096 * Z.of_nat i)) gp tp t0 t1 t2 s0v s1v (wz T) a1 a2 (wz 4096) a4 a5 a6 a7
                       s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                  F (wz 0x17290) fc None m (seg_rom usegs)).
Proof.
  induction n as [|n IH]; intros i P m0 m lo S0 T ra gp tp t0 t1 t2 s0v s1v a1 a2 a4 a5 a6 a7 s2v s3v s4v s5v s6v
    s7v s8v s9v s10v s11v t3 t4 t5 t6 F fc HLO HS0 HROOM HEXIT HT ST MI MU WM K;
    (step;
     rewrite (unsigned_lit (S0 - 4096 * Z.of_nat i)) by lia;
     replace (S0 - 4096 * Z.of_nat i - 4096) with (S0 - 4096 * Z.of_nat (S i)) by lia;
     assert (HA1 : lo <= S0 - 4096 * Z.of_nat (S i)) by lia;
     assert (HA2 : S0 - 4096 * Z.of_nat (S i) + 8 <= S0) by lia;
     assert (HA0 : S0 - 4096 * Z.of_nat (S i) < S0 - 4096 * Z.of_nat i) by lia;
     remember (S0 - 4096 * Z.of_nat (S i)) as A eqn:EA;
     pose proof (stk_store_ok m lo S0 A ST HA1 HA2) as SOK;
     step;
     lazymatch goal with |- context [Z_to_le_bytes 8 ?z] =>
       change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z)) end;
     store_done;
     step;
     assert (TS : bv_signed (wz T) = T) by (rewrite <- (gzw_small T) by lia; apply gzw_signed; lia);
     assert (AS : bv_signed (wz A) = A) by (rewrite <- (gzw_small A) by lia; apply gzw_signed; lia);
     if_cases K2; zify_cond K2; rewrite ?TS, ?AS in K2).
  - exfalso. lia.
  - subst A. apply K; try assumption; lia.
  - subst A.
    apply (IH (S i) P m0 _ lo S0 T); try assumption; try lia.
    intros i' m' Hi' HT' HL' ST' MI' MU' WM'. apply K; try assumption; lia.
  - subst A. apply K; try assumption; lia.
Qed.

(** The loop from the stack pointer it starts at. *)
Lemma probe_loop0 : forall (n : nat) (P : machine_state -> Prop) (m : mem) (lo S0 T : Z)
    (ra gp tp t0 t1 t2 s0v s1v a1 a2 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  0 <= lo -> S0 < 2 ^ 63 -> lo <= S0 - 4096 * Z.of_nat (S n) -> S0 - 4096 * Z.of_nat (S n) <= T -> T <= S0 ->
  stk usegs m lo S0 -> mem_inv usegs m ->
  (forall (i' : nat) (m' : mem), (0 < i')%nat -> S0 - 4096 * Z.of_nat i' <= T -> lo <= S0 - 4096 * Z.of_nat i' ->
     stk usegs m' lo S0 -> mem_inv usegs m' -> munch [(lo, S0)] m m' -> wmono usegs m m' ->
     evt usegs P (MS (mkR ra (wz (S0 - 4096 * Z.of_nat i')) gp tp t0 t1 t2 s0v s1v (wz T) a1 a2 (wz 4096) a4 a5 a6
                          a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                     F (wz 0x1729c) fc None m' (seg_rom usegs))) ->
  evt usegs P (MS (mkR ra (wz S0) gp tp t0 t1 t2 s0v s1v (wz T) a1 a2 (wz 4096) a4 a5 a6 a7
                       s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                  F (wz 0x17290) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros HLO HS0 HROOM HEXIT HT ST MI K.
  replace (wz S0) with (wz (S0 - 4096 * Z.of_nat 0)) by (f_equal; lia).
  apply (probe_loop n 0 P m m lo S0 T); try assumption; try lia.
  - apply munch_refl.
  - apply wmono_refl.
Qed.

(** Case 19's cell size: [(len + 15) & -16], [len] rounded up to 16. *)
Lemma land16 : forall len, 0 <= len < 2 ^ 63 ->
  len <= Z.land (len + 15) 18446744073709551600 <= len + 15
  /\ Z.land (len + 15) 18446744073709551600 mod 16 = 0.
Proof.
  intros len H.
  assert (E : Z.land (len + 15) 18446744073709551600 = (len + 15) / 16 * 16).
  { change 18446744073709551600 with (Z.land (Z.lnot (Z.ones 4)) (Z.ones 64)).
    rewrite (Z.land_comm (Z.lnot (Z.ones 4)) (Z.ones 64)), Z.land_assoc, Z.land_ones by lia.
    rewrite Z.mod_small by lia.
    rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
    rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity. }
  rewrite E. split; [Z.div_mod_to_equations; lia | apply Z.mod_mul; lia].
Qed.

(** snez (sltu from x0) of a small value: 0 exactly at 0; case 19's test of its two factors. *)
Lemma sltu0 : forall v, 0 <= v < 2 ^ 64 -> bv_unsigned (v_sltu (wz 0) (wz v)) = if v =? 0 then 0 else 1.
Proof.
  intros v Hv. unfold v_sltu, c_ltu, bv_ltu. rewrite (unsigned_lit v) by lia.
  replace (bv_unsigned (wz 0)) with 0 by reflexivity.
  destruct (Z.ltb_spec 0 v); destruct (Z.eqb_spec v 0); try lia; vm_compute; reflexivity.
Qed.

Lemma snez2 : forall a b, 0 <= a < 2 ^ 64 -> 0 <= b < 2 ^ 64 ->
  negb (bv_eqb (wz (Z.land (bv_unsigned (v_sltu (wz 0) (wz a))) (bv_unsigned (v_sltu (wz 0) (wz b))))) (wz 0))
  = negb ((a =? 0) || (b =? 0)).
Proof.
  intros a b Ha Hb. rewrite (sltu0 a Ha), (sltu0 b Hb).
  destruct (a =? 0), (b =? 0); vm_compute; reflexivity.
Qed.

Set Default Proof Using "All".

Section CaseR.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (M St) ptr DS IS.
Variable hops : h_ops (M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable stack_of : gz_fn -> Z.
Variable GZ_STACK : Z.
Hypothesis STK : forall f, 0 <= stack_of f <= GZ_STACK.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis GBIND : forall A B (m : M St A) (f : A -> M St B), gbind gops m f = mbind m f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis VLA_OPEN : forall B i (k : list Z -> M St B) s Q ms A bs,
  bytes_at usegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM usegs (k bs) s Q ms ->
  implM usegs (gbind gops (h_vla_open hops i) k) s Q ms.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM usegs (k tt) s Q ms -> implM usegs (gbind gops (h_vla_close hops) k) s Q ms.
Hypothesis L_cframe : forall c s m O sp sp' tp lo a n,
  env c s m O sp tp lo -> lo <= bv_unsigned sp' -> bv_unsigned sp' <= a -> a + n <= bv_unsigned sp ->
  client c s sp' a n.
Hypothesis L_fdrop : forall c s s' m m' sp X, frame c s s' m m' sp X ->
  (exists s0 m0 O sp0 tp lo, env c s0 m0 O sp0 tp lo /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X) ->
  frame c s s' m m' sp [].
Local Notation G := (gzst ptr DS IS).
Local Notation gzf := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation hworld := (hworld addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).
Local Notation at_join := (at_join addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).

Let igb := @UHarnessKit.igb St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gz_room_mono := @UHarnessKit.gz_room_mono St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_gen := @UHarnessKit.join_gen St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_after := @UHarnessKit.gzf_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_local := @UHarnessKit.gzf_local St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let mode_after := @UHarnessKit.mode_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hroom_after := @UHarnessKit.hroom_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Lemma frame_carryX : forall c s s' m m' sp X A cs,
  frame c s s' m m' sp X -> rw_cells usegs m A cs -> bv_unsigned sp <= A ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> outside X x) -> rw_cells usegs m' A cs.
Proof.
  intros c s s' m m' sp X A cs FRM H HA HX.
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_above & _).
  apply (rw_cells_agree usegs m m' A cs H). intros x Hx. eapply L_above; [exact FRM | lia | apply HX; lia].
Qed.

Variable rd_eof : St -> Z -> Prop.
Local Notation case_stmt_rd := (case_stmt_rd gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout
                                  dblocks iblocks env frame client rd_eof).

(** The input lies below 2^47: UBSan's pointer checks on it ([p + 1 = 0]) never fire. *)
Lemma hw_dp_bound : forall c s0st m00 lo sp0 tp rsav s m (r : option G) file dp rest,
  hworld c s0st m00 lo sp0 tp rsav s m r file dp rest -> 0 < dp /\ dp + zlen rest <= 2 ^ 47.
Proof.
  intros until rest. intros (_ & _ & ENV & _ & _ & _ & _ & _ & _ & _ & DPOS & DLO & _ & LO & _ & SPB).
  pose proof LAWS as (_ & L_stk & _).
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (STK FGztell) as STK0.
  lia.
Qed.

(** Case 19 from 0x17278 on this build (mv s3, sp; mul a0, a2, a1; addi a0, a0, 16; andi a0, a0, -16): the
    model's VLA size [len1 = vsz_fread sz n] ([sz * n], or 1 for a zero factor, harness patch 01); the build's cell
    of [(sz * n + 16) & -16] bytes (at least [sz * n + 1], so it holds the model's [len1]; its first [sz * n] never
    initialized), the stack probe over up to 16 pages (hworld's margin of 2^17 covers it), gzfread into the cell,
    the cell's end; the result is dropped.  This build has no VLA-bound check here. *)
Lemma c19_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) sz n
    (ra t0 t1 t2 a0 a3 a4 a5 a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  zrd_keep_law usegs addr zrd dblocks -> zri_keep_law usegs addr zri iblocks ->
  gzfread_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof ->
  rd_ok rd_eof r s ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= sz < 256 -> 0 <= n < 256 ->
  implM usegs (gbind gops (h_vla_open hops (VNone (vsz_fread sz n)))
                 (fun _ => gbind gops (gzfread gops gfuel sz n r)
                             (fun x => match x with (f, _, _) =>
                                         gbind gops (h_vla_close hops) (fun _ => gret gops (f, false)) end)))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 (wz sz) (wz n) a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen rest)) s10v s11v
             t3 t4 t5 t6)
        F (wz 0x17278) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros ZRDK ZRIK GZFREAD RDOK HW FRM ROOM HSZ HN.
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & ALG
                    & SPB).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as ST.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as LO0.
  pose proof (STK FGzfread) as STK0.
  rewrite unsigned_lit in ST by lia.
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  remember (sz * n) as len eqn:ELEN.
  assert (LEN : 0 <= len <= 65025) by (subst len; nia).
  pose (len1 := vsz_fread sz n).
  assert (LEN1 : len <= len1 <= len + 1 /\ 1 <= len1 <= 65025)
    by (unfold len1, vsz_fread; destruct (Z.eqb_spec sz 0), (Z.eqb_spec n 0); cbn [orb]; subst len; nia).
  destruct (land16 (len + 1) ltac:(lia)) as (AL1 & AL2).
  replace (len + 1 + 15) with (len + 16) in AL1, AL2 by lia.
  clear DATA CELLS.
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 6 step.
  try rewrite (unsigned_lit n) by lia.
  try rewrite (unsigned_lit sz) by lia.
  try rewrite (unsigned_lit (n * sz)) by nia.
  try rewrite (Z.mod_small (n * sz)) by nia.
  try rewrite (Z.mul_comm n sz).
  try rewrite <- ELEN.
  try rewrite (unsigned_lit (len + 16)) by lia.
  set (al := Z.land (len + 16) 18446744073709551600) in *.
  try rewrite (unsigned_lit al) by lia.
  try rewrite (unsigned_lit (bv_unsigned sp0 + -192)) by lia.
  (* the probe: up to 16 pages below the mode cell *)
  apply (probe_loop0 15 _ m lo (bv_unsigned sp0 + -192) (bv_unsigned sp0 + -192 - al)); try assumption; try lia.
  intros i' m' Hi' HT' HL' ST' MI' MU' WM'.
  do 3 step. apply evt_done.
  set (A := bv_unsigned sp0 + -192 - al) in *.
  destruct (stk_carve usegs m' lo (bv_unsigned sp0 + -192) (Z.to_nat al) ST' ltac:(lia)) as (STL & junk & FR).
  replace (bv_unsigned sp0 + -192 - Z.of_nat (Z.to_nat al)) with A in STL, FR by (subst A; lia).
  pose proof (rw_cells_split_CB usegs m' A [] (Z.to_nat al) junk [] [Z.to_nat len; Z.to_nat (al - len)] FR
                ltac:(cbn [sum_nat]; lia)) as FRS.
  clear FR. cbn [app mk_CB_cells] in FRS.
  lazymatch type of FRS with rw_cells _ ?mm _ (?c2 :: ?c3 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c2] [c3] FRS) as [DST REST]; clear FRS
  end.
  cbn [cells_size csize Nat.add] in DST, REST.
  replace (A + Z.of_nat (Z.to_nat len + 0)) with (A + len) in REST by lia.
  pose proof (rw_cells_CB_len _ _ _ _ DST) as LDST.
  lazymatch type of DST with rw_cells _ ?mm _ [CB _ ?jc] =>
    pose proof (u8arr_of_rw_cells usegs mm A _ _ DST) as UC; set (cel := jc) in *
  end.
  assert (VL : vsz_fread sz n = len1) by reflexivity.
  pose proof (rw_cells_bytes_at _ _ _ _ REST) as RB. cbn [cells_bytes cbytes] in RB. rewrite app_nil_r in RB.
  pose proof (rw_cells_CB_len _ _ _ _ REST) as LREST.
  lazymatch type of RB with bytes_at _ _ _ ?jr =>
    eapply (VLA_OPEN _ _ _ _ _ _ A (map bv_unsigned (firstn (Z.to_nat len1) (cel ++ jr))));
      [ apply vla_none_bytes; [exact (proj1 UC) | rewrite LDST, Z2Nat.id by lia; exact RB]
      | split; [cbv beta iota; unfold zlen; rewrite length_map, length_firstn, length_app, LDST, LREST, VL; lia
               | apply unsigned_bytes_range] | ]
  end.
  clear RB LREST.
  cbv beta.
  pose proof (gzf_local c s m m' file r sp0 tp lo ZRDK ZRIK ENV GZF API MU' WM' ltac:(lia)) as GZF1.
  assert (MU1 : munch ((lo, bv_unsigned (wz (bv_unsigned sp0 + -192))) :: fp_of addr (owned r)) m m')
    by (rewrite unsigned_lit by lia; apply (munch_weaken [(lo, bv_unsigned sp0 + -192)]);
        [intros ? [Hx _]; split; [exact Hx | exact I] | assumption]).
  pose proof (L_push _ _ _ _ _ _ (wz A) _ _ ENV ltac:(rewrite !unsigned_lit by lia; lia) MU1 WM' MI') as ENVA.
  pose proof (proj1 (L_own _ _ _ _ _ _ _ _ ENV MU1 WM' MI')) as ENV1.
  pose proof (L_cframe _ _ _ _ _ (wz A) _ _ A len ENV1 ltac:(rewrite unsigned_lit by lia; lia)
                ltac:(rewrite unsigned_lit by lia; lia) ltac:(rewrite unsigned_lit by lia; lia)) as CLA.
  pose proof (gz_room_mono r (Z.of_nat k * 2 ^ 61 + 2 ^ 32) len
                ltac:(assert (0 <= 2 ^ 61) by (apply Z.pow_nonneg; lia); nia) (proj1 ROOM)) as ROOMS.
  pose proof (GZFREAD r file A sz n ltac:(lia) ltac:(lia) ltac:(nia) API ltac:(rewrite <- ELEN; exact ROOMS))
    as GC.
  rewrite <- ELEN in GC.
  eapply igb.
  { eapply GC.
    - exact ENVA.
    - split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
      split; [split; [exact GZF1 | reflexivity] |]. split; [| exact RDOK].
      split; [lia |]. split; [lia |]. split; [exact CLA |]. exists cel. split; [lia | exact UC].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. Z.div_mod_to_equations. lia.
    - exact FRM. }
  intros [[r' rr] byts] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m'' & E & FRM' & ENV' & FRAME' & KEEP' & ((RES' & RNG' & STEP' & API') & RD' & BYT & (bs' & LBS'
                    & UBS'))).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API', RD'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF1 RES' STEP') as GZF'. cbn [fst] in GZF'.
  pose proof (mode_after _ _ _ _ _ _ _ _ GZF1 GZF' STEP' MOK) as MOK'.
  pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF1 GZF' STEP' ltac:(lia) ROOM) as ROOM'.
  pose proof (L_fl c s m m' (wz (bv_unsigned sp0 + -192)) [] lo ltac:(rewrite unsigned_lit by lia; exact MU') WM'
                ltac:(do 3 eexists; split; [eassumption| lia]))
    as FA.
  pose proof (L_ftr _ _ _ _ _ _ _ _ _ FA
                (L_fdrop _ _ _ _ _ _ [(A, A + len)]
                   (L_fmono _ _ _ _ _ (wz (bv_unsigned sp0 + -192)) _ _ _ FRAME'
                      ltac:(rewrite !unsigned_lit by lia; lia) ltac:(intros ? Hxx; exact Hxx))
                   ltac:(exists s0st, m00, [], sp0, tp, lo; split; [exact ENV0 | apply Forall_cons;
                           [cbn [fst snd]; rewrite unsigned_lit by lia; lia | apply Forall_nil]])))
    as FRAMEC.
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRAME') in REST;
    [| rewrite unsigned_lit by lia; lia | intros x Hx; cbn [outside]; split; [lia | exact I]].
  assert (ENV2 : env c s' m'' (owned r') (wz (bv_unsigned sp0 + -192)) tp lo).
  { eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |].
    rewrite !unsigned_lit by lia.
    pose proof (stk_of_rw_cells _ _ _ _ (rw_cells_of_u8arr usegs _ _ _ UBS')) as KS1.
    pose proof (stk_of_rw_cells _ _ _ _ REST) as KS2.
    cbn [cells_size csize Nat.add] in KS1, KS2. rewrite Nat.add_0_r in KS1, KS2.
    replace (A + Z.of_nat (length bs')) with (A + len) in KS1 by lia.
    replace (A + len + Z.of_nat (Z.to_nat (al - len))) with (bv_unsigned sp0 + -192) in KS2 by (subst A; lia).
    apply (stk_merge usegs _ _ (A + len) _ KS1 KS2). lia. }
  (* the cell's end, then the join *)
  replace (ret_pc (wz 94888)) with (wz 94888) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. apply VLA_CLOSE. cbv beta. rewrite GRET. apply implM_ret.
  run_until 95336. apply evt_done.
  eapply (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m'' r' file);
    [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
Qed.

(** [c19_tail] with the old build's a0 (the VLA's size [len1]) named: on this build a0 is overwritten at once
    (mul a0, a2, a1), so this is [c19_tail] at a0 = [len1]. *)
Lemma c19_body : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) sz n
    len1 (ra t0 t1 t2 a3 a4 a5 a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  zrd_keep_law usegs addr zrd dblocks -> zri_keep_law usegs addr zri iblocks ->
  gzfread_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof ->
  rd_ok rd_eof r s ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= sz < 256 -> 0 <= n < 256 -> len1 = (if (sz =? 0) || (n =? 0) then 1 else sz * n) ->
  implM usegs (gbind gops (h_vla_open hops (VNone (vsz_fread sz n)))
                 (fun _ => gbind gops (gzfread gops gfuel sz n r)
                             (fun x => match x with (f, _, _) =>
                                         gbind gops (h_vla_close hops) (fun _ => gret gops (f, false)) end)))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) (wz len1) (wz sz) (wz n) a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen rest)) s10v s11v
             t3 t4 t5 t6)
        F (wz 0x17278) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros ZRDK ZRIK GZFREAD RDOK HW FRM ROOM HSZ HN HL1.
  exact (c19_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp pre rest sz n ra t0 t1 t2 (wz len1) a3 a4 a5 a6 a7
           s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 F fc ZRDK ZRIK GZFREAD RDOK HW FRM ROOM HSZ HN).
Qed.

(** Case 19, gzfread(cell, sz, n, file): [sz] and [n] the operand bytes, each 8 when missing; the cell of
    [sz * n] bytes is never initialized. *)
Lemma case19_rd :
  zrd_keep_law usegs addr zrd dblocks -> zri_keep_law usegs addr zri iblocks ->
  gzfread_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof ->
  case_stmt_rd 19.
Proof.
  intros ZRDK ZRIK GZFREAD.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc RDOK HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  pose proof (hw_dp_bound _ _ _ _ _ _ _ _ _ _ _ _ _ HW) as DB.
  change (wz (jt 19)) with (wz 94152).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|e [|f d3]].
  - (* no operand: 8 * 8 *)
    cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    change (zlen (@nil Z)) with 0.
    run_until 0x17278. apply evt_done.
    replace (dp + zlen [b] - 0) with (dp + zlen [b]) by lia.
    eapply (c19_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] 8 8); try assumption; lia.
  - (* one operand: e * 8 *)
    cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    pose proof (u8ro_read usegs _ dp (gz_bytes [b; e]) 1 (Z_to_bv 8 e) _ DATA eq_refl ltac:(lia) eq_refl) as RD1.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    change (zlen [e]) with 1 in *. change (zlen [b; e]) with 2 in *. change (zlen (@nil Z)) with 0.
    step. step. br_lit. step. step. if_cases K2; zify_cond K2.
    { exfalso. rewrite ?Z.mod_small in K2 by lia. lia. }
    run_until 0x17278. apply evt_done.
    rewrite (zxb_wz e) by lia.
    replace (dp + 2 - 0) with (dp + zlen [b; e]) by (change (zlen [b; e]) with 2; lia).
    eapply (c19_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; e] [] e 8); try assumption; lia.
  - (* two operands: e * f *)
    cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    pose proof (u8ro_read usegs _ dp (gz_bytes (b :: e :: f :: d3)) 1 (Z_to_bv 8 e) _ DATA eq_refl ltac:(lia) eq_refl)
      as RD1.
    pose proof (u8ro_read usegs _ dp (gz_bytes (b :: e :: f :: d3)) 2 (Z_to_bv 8 f) _ DATA eq_refl ltac:(lia) eq_refl)
      as RD2.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail DRNG))) as FR. cbv beta in FR.
    assert (ZL : zlen (b :: e :: f :: d3) = zlen d3 + 3) by (rewrite !zlen_cons1; lia).
    assert (ZL0 : 0 <= zlen d3) by (unfold zlen; lia).
    assert (ZL1 : zlen (e :: f :: d3) = zlen d3 + 2) by (rewrite !zlen_cons1; lia).
    run_to_br. if_cases K; zify_cond K;
      try (exfalso; rewrite ?ZL, ?ZL1 in K; rewrite ?unsigned_lit in K by lia; rewrite ?Z.mod_small in K by lia; lia).
    run_to_br. if_cases K2; zify_cond K2;
      try (exfalso; rewrite ?ZL, ?ZL1 in K2; rewrite ?unsigned_lit in K2 by lia; rewrite ?Z.mod_small in K2 by lia;
           lia).
    run_to_br. if_cases K3; zify_cond K3;
      try (exfalso; rewrite ?ZL, ?ZL1 in K3; rewrite ?unsigned_lit in K3 by lia; rewrite ?Z.mod_small in K3 by lia;
           lia).
    run_to_br. if_cases K4; zify_cond K4;
      try (exfalso; rewrite ?ZL, ?ZL1 in K4; rewrite ?unsigned_lit in K4 by lia; rewrite ?Z.mod_small in K4 by lia;
           lia).
    run_until 0x17278. apply evt_done.
    rewrite (zxb_wz e), (zxb_wz f) by lia.
    replace (zlen (b :: e :: f :: d3) + -3) with (zlen d3) by lia.
    assert (DP3 : dp + zlen (b :: e :: f :: d3) - zlen d3 = dp + zlen [b; e; f])
      by (rewrite ZL; change (zlen [b; e; f]) with 3; lia).
    rewrite DP3.
    eapply (c19_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; e; f] d3 e f); try assumption; lia.
Qed.

End CaseR.
