(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                  (md5         ) with the patch list                            (17 patches). sto_need composed over the both IbA_Sto1a: IBVARS3S on x25 / x21 / x24; premises x17 = the address of next and x28 = 2 in place of x26 = in(); ib_in_rng gives 0 < P (for the byte lemmas' premise 0 < x); kept lists [10; 11; 12; 18; 21; 24; 25] and [1; 10; 11; 12; 18; 21; 24; 25]. ib_mframe_w is the template's. sto_need, ib_in_rng and IBVARS3S are RE-STATED. *)
(* ZIB_A, arm group Stored (g-residue,           ): STORED's NEEDBITS(32) loop over the walk's relation on the dsl
   ASan image (the twin of                           ): from the loop head +0x4d8 it runs to the check (ARun) or
   reaches in() with no input left (ALeave). Also two helpers for any arm: a store inside the ranges ib_mframe allows
   to change keeps ib_mframe (ib_mframe_w), and the buffer next's bytes lie in (ib_in_rng). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto5a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* BOTH (b3): on the both image hold / bits / have are x25 / x21 / x24 in every arm (IbCtx6a's IBVARS: the same
   three conjuncts); put is a frame cell and STORED's arm moves nothing of the context. The ASan note follows. *)
(** zlib 1.4 (                       ): inside STORED the arm moves put from a2 into s6 (`mv s6,a2` at + 0x490,
    IbA_Sto1a) and the NEEDBITS walk writes a2, so the loop's locals in registers are hold, bits and have, and IbCtx6a's
    IBFIX holds without its s6 = strm conjunct (IBFIXL); STORED's refusal stub (+ 0x2750) reloads s6 from frame 264. *)
Definition IBVARS3S (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)).

(* a register a walk kept: walk getr R' r back through the walks' keep facts *)
Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r) by reflexivity
  | H : forall q, getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r)
  end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Need.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.

  (** a store inside the ranges ib_mframe lets change *)
  Lemma ib_mframe_w : forall (M : word -> option byte) (a : Z) (bs : list byte),
    0 <= a -> a + Z.of_nat (length bs) <= 2 ^ 64 ->
    (forall x, a <= x < a + Z.of_nat (length bs) ->
       (fa_of (bc_sp v) <= x < bc_sp v) \/ (bc_NF v + 32 <= x < bc_NF v + 40)
       \/ (bc_CSP v - IB_CSTK <= x < bc_CSP v) \/ (bc_S v <= x < bc_S v + 7176) \/ (bc_ZP v <= x < bc_ZP v + 56)
       \/ (bc_CP v + 12 <= x < bc_CP v + 36) \/ (bc_CP v + 40 <= x < bc_CP v + 48) \/ (bc_W v <= x < bc_W v + bc_WN v)) ->
    ib_mframe v M (wbytes M (zw a) bs).
  Proof.
    intros M a bs H0 H1 Hin. split; [intros x Hx; apply wbytes_grows, Hx|].
    intros x X1 X2 X3 X4 X5 X6 X7 X8. apply wbytes_inside; [lia | lia |].
    intros Hx. destruct (Hin _ Hx) as [H|[H|[H|[H|[H|[H|[H|H]]]]]]];
      [apply X1 | apply X2 | apply X3 | apply X5 | apply X6 | apply X7; left | apply X7; right | apply X8]; exact H.
  Qed.

  (** the buffer next's bytes lie in: strm->next_in's (NIN) or in()'s last (INP) *)
  Lemma ib_in_rng : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    exists P L, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P L /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1))
      /\ 0 < P /\ 0 < L /\ P + L <= 2 ^ 47 /\ P <= I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))
      /\ I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) <= P + L /\ L < 2 ^ 31 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng P L
      /\ (P + L <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 32 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 40 <= P) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M P L.
  Proof.
    intros b I0 M HM Hhv.
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & CN4).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & _).
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & ZI & ZN & _).
    pose proof (bm_inrng _ _ _ _ HM) as (Hh0 & Hr). unfold IB_NFR in *.
    destruct Hr as [Hr | [Hr | Hr]]; [lia | exists (bc_NIN v), (bc_NN v) | exists (bc_INP v), (bc_INN v)].
    - assert (L0 : 0 < bc_NN v) by lia. pose proof (CN4 L0) as NIN0.
      pose proof (ptw_iv (bc_NIN v) (bc_NN v) (bc_NF v) 64 L0 ltac:(lia)
                    (fun y Hy => proj2 (proj2 (bx_d_sN v C y Hy)))) as D.
      assert (T : bc_NIN v + bc_NN v <= 2 ^ 47) by (clear - Am_n L0 CN1; unfold amem_rng, SHB, HIGHMEM_LO in Am_n; lia).
      split; [exact (conj (fp_nin v RNG FP L0) (fp_shNIN v RNG FP L0))|].
      repeat split; try lia; [exact Am_n | exact (ZN L0)].
    - assert (L0 : 0 < bc_INN v) by lia.
      pose proof (ptw_iv (bc_INP v) (bc_INN v) (bc_NF v) 64 L0 ltac:(lia)
                    (fun y Hy => proj2 (proj2 (bx_d_sI v C y Hy)))) as D.
      assert (T : bc_INP v + bc_INN v <= 2 ^ 47) by (clear - Am_I L0 CI1; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
      split; [exact (conj (fp_inp v RNG FP L0) (fp_shINP v RNG FP L0))|].
      repeat split; try lia; [exact Am_I | exact (ZI L0)].
  Qed.

  (** NEEDBITS(32)'s loop, from its head: it runs to the check (ARun) or reaches in() with no input (ALeave, after
      taking every unread byte) *)
  Lemma sto_need : forall (k : nat) (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIXL v R -> IBVARS3S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = 8 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = 16
     \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = 24) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    (forall j, 0 <= j < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
               0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + j) < 256) ->
    32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + 8 * Z.of_nat k ->
    match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.NEEDBITS_k k 32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) with
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun _ w1 => exists R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto1a.sto_H) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto1a.sto_E) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 32, 8)] M M1
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b w1) I0 M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIXL v R1 /\ IBVARS3S w1 R1
        /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 18; 21; 24; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q)
        /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) < 2 ^ 64 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) = 32
        /\ (forall j, 0 <= j < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c w1)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) + j) < 256)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave w1 => exists R1 M1,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto1a.sto_H) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 32, 8)] M M1
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b w1) I0 M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIXL v R1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) = 0
        /\ w1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbPull6a.pulls (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1))
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto1a.sto_R
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1))
        /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 18; 21; 24; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q)
        /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) = 8 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) = 16 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) = 24)
        /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + 8 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARet _ _ => False
    end.
  Proof.
    induction k as [|k IH]; intros b I0 R M HM HF HV G10 G17 G28 Hb4 Hh Hin Hk.
    { exfalso. cbn in Hk. lia. }
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4). pose proof HV as (V25 & V21b & V24).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_inrng _ _ _ _ HM) as (Hv0 & _).
    destruct (Z.eq_dec (ir_have (w_r (b_w b))) 0) as [H0|H1].
    - (* no input: up to in() *)
      rewrite (needbits_k_leave k 32 (b_w b) ltac:(lia) H0).
      rewrite H0 in V24.
      destruct (sto_hd_call RNG M R (fa_of (bc_sp v)) (bc_NF v) (bc_CP v) (ir_bits (w_r (b_w b))) F9 G10 V24 G17
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(apply (ib_fslot v M); [exact Hfr | unfold ib_fslots;
                        cbn [In]; repeat (first [left; reflexivity | right])])
                  ltac:(apply (ib_fslot v M); [exact Hfr | unfold ib_fslots;
                        cbn [In]; repeat (first [left; reflexivity | right])])
                  (fp_frame472 v RNG FP C))
        as (R1 & MS & R1_10 & R1_11 & R1_1 & R1_18 & FR1).
      exists R1, M. split; [exact MS|]. split; [apply ib_mframe_refl|]. split; [apply agree_out_refl|].
      split; [destruct b; exact HM|]. split; [unfold IBFIXL; keepr; exact HF|].
      split; [exact H0|]. split; [rewrite H0; reflexivity|].
      split; [keepr; exact V25|]. split; [keepr; exact V21b|].
      split; [exact R1_10|]. split; [exact R1_11|]. split; [exact R1_1|]. split; [exact R1_18|].
      split; [intros q Hq; apply FR1; eapply reg_in_sub; [| exact Hq]; reflexivity|].
      split; [exact Hb4|]. split; [exact Hh | lia].
    - (* one byte off next *)
      rewrite (needbits_k_pull k 32 (b_w b) ltac:(lia) H1).
      destruct (ib_in_rng b I0 M HM ltac:(lia)) as (P & L & (Rp & Rpsh) & HP & HL & HPL & Hx & Hxe & HL31 & AmP & DPN & Zp).
      assert (Hhv : 0 < ir_have (w_r (b_w b)) < 2 ^ 31) by lia.
      pose proof (bm_in _ _ _ _ HM) as Min. pose proof (Min 0 ltac:(lia)) as Cby. cbv beta in Cby.
      rewrite Z.mul_0_r, !Z.add_0_r in Cby.
      pose proof (Hin 0 ltac:(lia)) as Hby. rewrite Z.add_0_r in Hby.
      pose proof (ibmem_pull1 v C b I0 M HM ltac:(lia)) as HM1.
      assert (Ph : ir_hold (w_r (pull1 (b_w b)))
                   = ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))
                                             * 2 ^ ir_bits (w_r (b_w b))) by (apply pull1_hold; lia).
      assert (Pb : ir_bits (w_r (pull1 (b_w b))) = ir_bits (w_r (b_w b)) + 8)
        by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
      assert (Pv : ir_have (w_r (pull1 (b_w b))) = ir_have (w_r (b_w b)) - 1)
        by (unfold pull1; cbn [w_r wset_r ir_have]; apply wrap32_id; lia).
      assert (Pin : forall j, 0 <= j < ir_have (w_r (pull1 (b_w b))) ->
                    0 <= arr_get (ic_input (w_c (pull1 (b_w b)))) (ir_next (w_r (pull1 (b_w b))) + j) < 256).
      { intros j Hj. rewrite Pv in Hj. unfold pull1. cbn [w_c w_r wset_r ir_next].
        replace (ir_next (w_r (b_w b)) + 1 + j) with (ir_next (w_r (b_w b)) + (1 + j)) by lia. apply Hin. lia. }
      assert (Ph2 : 0 <= ir_hold (w_r (pull1 (b_w b))) < 2 ^ ir_bits (w_r (pull1 (b_w b)))).
      { rewrite Ph, Pb. pose proof (pull1_lt (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                                     (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))) Hh ltac:(lia) Hby).
        assert (0 < 2 ^ ir_bits (w_r (b_w b))) by (apply Z.pow_pos_nonneg; lia). nia. }
      assert (WN : forall y : word, bc_NF v + 32 <= bv_unsigned y < bc_NF v + 40 -> M y <> None)
        by (intros y Hy; apply (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia).
      assert (MF1 : ib_mframe v M (wbytes M (zw (bc_NF v + 32))
                                          (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1)))).
      { apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; [lia | lia | intros y Hy; right; left; lia]. }
      assert (AG1 : agree_out [(bc_NF v + 32, 8)] M (wbytes M (zw (bc_NF v + 32))
                                                       (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1)))).
      { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
        intros y Hy. cbn [in_franges]. rewrite length_Z_to_le_bytes in Hy. cbn in Hy. lia. }
      destruct (sto_hd_go RNG M R (ir_bits (w_r (b_w b))) (ir_have (w_r (b_w b))) G10 V24 ltac:(lia) Hhv)
        as (R0 & MS0 & R0_18 & FR0).
      destruct (Z_le_gt_dec (ir_bits (w_r (b_w b))) 16) as [B16|B24].
      + (* back to the head *)
        destruct (sto_byte_h RNG M R0 (bc_NF v) (I0 + ir_next (w_r (b_w b))) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                    (ir_have (w_r (b_w b))) (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))) P L
                    ltac:(keepr; exact G17) ltac:(keepr; exact F23) ltac:(keepr; exact V25) ltac:(keepr; exact V21b)
                    R0_18 ltac:(keepr; exact V24) ltac:(keepr; exact G28) ltac:(lia) Hh ltac:(lia) Hhv Hby
                    ltac:(lia) HL HPL ltac:(lia) ltac:(lia) AmP Am_N DPN Zp
                    (bm_next _ _ _ _ HM) Cby WN (fp_nfslot v RNG FP) Rp Rpsh)
          as (R1 & MS1 & R1_25 & R1_21 & R1_10 & R1_24 & FR1).
        assert (HF1 : IBFIXL v R1) by (unfold IBFIXL; keepr; exact HF).
        assert (HV1 : IBVARS3S (pull1 (b_w b)) R1).
        { unfold IBVARS3S. rewrite Ph, Pb, Pv. split; [exact R1_25|]. split; [exact R1_21 | exact R1_24]. }
        specialize (IH (bset_w b (pull1 (b_w b))) I0 R1 _ HM1 HF1 HV1 ltac:(cbn [b_w bset_w]; rewrite Pb; exact R1_10)
                      ltac:(keepr; exact G17) ltac:(keepr; exact G28)
                      ltac:(cbn [b_w bset_w]; rewrite Pb; lia) Ph2 Pin
                      ltac:(cbn [b_w bset_w]; rewrite Pb; lia)).
        cbn [b_w bset_w] in IH.
        destruct (NEEDBITS_k k 32 (pull1 (b_w b))) as [[] w2 | w2 | rc w2]; [| | exact IH].
        * destruct IH as (R2 & M2 & MS2 & MF2 & AG2 & HM2 & HF2 & HV2 & FR2 & Hh2 & Hb2 & Hin2 & Ks2 & Kp2 & Kl2).
          exists R2, M2.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2))|].
          split; [eapply (ib_mframe_trans v); [exact MF1 | exact MF2]|].
          split; [exact (agree_out_trans _ _ _ _ AG1 AG2)|].
          split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2|].
          split; [intros q Hq; rewrite (FR2 q Hq); rewrite (FR1 q) by (eapply reg_in_sub; [| exact Hq]; reflexivity);
                  apply FR0; eapply reg_in_sub; [| exact Hq]; reflexivity|].
          split; [exact Hh2|]. split; [exact Hb2|]. split; [exact Hin2|]. split; [exact Ks2|].
          split; [exact Kp2 | exact Kl2].
        * destruct IH as (R2 & M2 & MS2 & MF2 & AG2 & HM2 & HF2 & Hz2 & E2 & IH).
          exists R2, M2.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2))|].
          split; [eapply (ib_mframe_trans v); [exact MF1 | exact MF2]|].
          split; [exact (agree_out_trans _ _ _ _ AG1 AG2)|].
          split; [exact HM2|]. split; [exact HF2|]. split; [exact Hz2|].
          split; [rewrite E2, Pv; replace (Z.to_nat (ir_have (w_r (b_w b)))) with (S (Z.to_nat (ir_have (w_r (b_w b)) - 1)))
                                    by lia; reflexivity|].
          destruct IH as (Q26 & Q18 & Q10 & Q11 & Q1 & Q19 & QF & Qb4 & Qh & Qbits).
          split; [exact Q26|]. split; [exact Q18|]. split; [exact Q10|]. split; [exact Q11|]. split; [exact Q1|].
          split; [exact Q19|].
          split; [intros q Hq; rewrite (QF q Hq); rewrite (FR1 q) by (eapply reg_in_sub; [| exact Hq]; reflexivity);
                  apply FR0; eapply reg_in_sub; [| exact Hq]; reflexivity|].
          split; [exact Qb4|]. split; [exact Qh|].
          rewrite Qbits, Pb, Pv. lia.
      + (* the last byte: to the check *)
        assert (B24' : ir_bits (w_r (b_w b)) = 24) by lia.
        rewrite B24' in V21b, G10, Hh, Ph, Pb, R0_18.
        destruct (sto_byte_e RNG M R0 (bc_NF v) (I0 + ir_next (w_r (b_w b))) (ir_hold (w_r (b_w b)))
                    (ir_have (w_r (b_w b))) (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))) P L
                    ltac:(keepr; exact G17) ltac:(keepr; exact F23) ltac:(keepr; exact V25) ltac:(keepr; exact V21b)
                    R0_18 ltac:(keepr; exact V24) ltac:(keepr; exact G28) ltac:(lia) Hh Hhv Hby
                    ltac:(lia) HL HPL ltac:(lia) ltac:(lia) AmP Am_N DPN Zp
                    (bm_next _ _ _ _ HM) Cby WN (fp_nfslot v RNG FP) Rp Rpsh)
          as (R1 & MS1 & R1_25 & R1_21 & R1_24 & FR1).
        rewrite (needbits_k_done k 32 (pull1 (b_w b)) ltac:(lia)).
        exists R1, (wbytes M (zw (bc_NF v + 32)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))).
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 MS1)|].
        split; [exact MF1|]. split; [exact AG1|].
        split; [exact HM1|]. split; [unfold IBFIXL; keepr; exact HF|].
        split.
        { unfold IBVARS3S. rewrite Ph, Pb, Pv. split; [exact R1_25|]. split; [exact R1_21 | exact R1_24]. }
        split; [intros q Hq; rewrite (FR1 q) by (eapply reg_in_sub; [| exact Hq]; reflexivity);
                apply FR0; eapply reg_in_sub; [| exact Hq]; reflexivity|].
        split; [unfold pull1; cbn [w_r wset_r ir_hold]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range|].
        split; [exact Pb|]. split; [exact Pin|]. split; [reflexivity|]. split; reflexivity.
  Qed.
End Need.
End FXG.
