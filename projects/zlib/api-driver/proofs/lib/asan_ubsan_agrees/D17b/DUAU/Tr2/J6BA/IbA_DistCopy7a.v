(*            (shared C5               , rules                ):                                    ,                 11-15 text                                 (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                   1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(* b1 (                ), seat of             ,             the both twin (ASan + UBSan) of                        no
   machine step of its own; dk_trip_room is RE-STATED in words over       's both walks (IbA_DistCopy1a's dk_enter /
   dk_room / dk_or_stop / dk_or_go / dk_pathA), b3's laid IbCb6a.ib_out_run and IbOut6a.ibmem_room, and my
   IbA_DistCopy6a (DKH, dk_post, dk_rest). wbytes_indep, wbytes_swap and hd7 keep the template's words. What the
   both loop does differently:
   - the trip starts at MATCH's head dk_M (my both DKH's point) with dk_enter; left = 0 is READ from its cell
     FA + 376; ROOM stores whave := wsize and left's cell := wsize ONLY (the template's first store of 0 is gone:
     two stores, not three);
   - out() clobbers a7 and t3 (b3's ib_out_run frame); both return paths reload a7 from slot 472 (dk_or_stop: on to
     inf_leave with ret = -5 in x10 and x18 and a7 = the address of next, what b3's both ib_arm_post / IBVARSL ask;
     dk_or_go: t3 := 2 too);
   - after ROOM put is the window's start in s3 while its cell FA + 328 holds the old put: IBMEM stays "up to put"
     (bput, as in the template) until the trip's end stores the new one; the path run stores length - cp and
     left - cp (b3's ibmem_lenst and ibmem_f400).
   The proof's names (H22, C400, R1_22 ..) are the template's where they still fit. *)
(* ZIB_A, arm group LEN (g-residue,           ): one trip of MATCH's copy loop with no room left, over the walk's
   relation on the dsl ASan image (the twin of                    ). From the trip's head dk_H with left = 0: ROOM's
   flush (IbA_DistCopy1a.dk_room: frame 400 := 0, whave := wsize, frame 400 := wsize, put := window) and out(out_desc,
   window, wsize) (IbCb6a.ib_out_run, IbOut6a.ibmem_room); out() says stop: inf_leave with Z_BUF_ERROR (dk_or_stop);
   else path A with left = wsize (offset >= 1) and the rest of the trip (IbA_DistCopy6a.dk_rest). IBMEM is of the
   state with frame 288's put (bput) until the trip's end stores the new put. *)
(* zlib 1.4 (G, subagent of           ,           ), what holds NOW where the comment above differs: ROOM writes
   frame 392 (left), not frame 400; put is in a2 / s3, never stored by the trip; IbA_DistCopy6a.DKH has s4 (x20, the
   shadow address of state->length) as a register fact, passed on through out() (a callee-saved register).
   out() REFUSING: the path + 0x207c -> + 0x2728 -> inf_leave (`li s8,-5; li s3,-5; j +0x2764`) does not write s6,
   and no walk from dk_H to out()'s entry does (IbA_DistCopy1a.dk_room's frame list), so the leave end gives IBFIX
   (the IBFIX set,             's        of       ): proved here from DKH's IBFIX through the three frame clauses. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_DistCopy0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCb6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbOut6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbWin6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistCopy1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistCopy4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistCopy5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistCopy6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** a store's bytes do not depend on the memory under them, so two stores to apart ranges commute (pointwise) *)
Lemma wbytes_indep : forall bs m m' (addr x : word),
  bv_unsigned addr + Z.of_nat (length bs) <= 2 ^ 64 ->
  bv_unsigned addr <= bv_unsigned x < bv_unsigned addr + Z.of_nat (length bs) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m addr bs x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m' addr bs x.
Proof.
  induction bs as [|b rest IH]; intros m m' addr x Hnw Hx; cbn [length] in *; [lia|].
  cbn [wbytes].
  destruct (Z.eq_dec (bv_unsigned x) (bv_unsigned addr)) as [E|NE].
  - assert (Heq : bv_eqb x addr = true) by (unfold bv_eqb; apply Z.eqb_eq; exact E).
    destruct rest as [|b' rest'].
    + cbn [wbytes]. rewrite Heq. reflexivity.
    + assert (Hu1 : bv_unsigned (addr + 1) = bv_unsigned addr + 1) by (apply u_add1; cbn [length] in Hnw; lia).
      rewrite !wbytes_below by (cbn [length] in *; lia). cbv beta. rewrite Heq. reflexivity.
  - assert (Hu1 : bv_unsigned (addr + 1) = bv_unsigned addr + 1) by (apply u_add1; lia).
    apply IH; lia.
Qed.

Lemma wbytes_swap : forall m (a1 a2 : Z) bs1 bs2 (x : word),
  0 <= a1 < 2 ^ 64 -> a1 + Z.of_nat (length bs1) <= 2 ^ 64 -> 0 <= a2 < 2 ^ 64 -> a2 + Z.of_nat (length bs2) <= 2 ^ 64 ->
  (a1 + Z.of_nat (length bs1) <= a2 \/ a2 + Z.of_nat (length bs2) <= a1) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a1) bs1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a2) bs2 x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a2) bs2) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a1) bs1 x.
Proof.
  intros m a1 a2 bs1 bs2 x H1 H2 H3 H4 D.
  assert (U1 : bv_unsigned (zw a1) = a1) by (apply u_zw_small; lia).
  assert (U2 : bv_unsigned (zw a2) = a2) by (apply u_zw_small; lia).
  destruct (Z_le_dec a1 (bv_unsigned x)) as [L1|L1]; [destruct (Z_lt_dec (bv_unsigned x) (a1 + Z.of_nat (length bs1))) as [R1|R1]|].
  - rewrite (wbytes_inside _ a2) by lia. apply wbytes_indep; lia.
  - destruct (Z_le_dec a2 (bv_unsigned x)) as [L2|L2]; [destruct (Z_lt_dec (bv_unsigned x) (a2 + Z.of_nat (length bs2))) as [R2|R2]|].
    + rewrite (wbytes_inside _ a1 bs1) by lia. apply wbytes_indep; lia.
    + rewrite (wbytes_inside _ a2) by lia. rewrite (wbytes_inside _ a1) by lia.
      rewrite (wbytes_inside _ a1) by lia. rewrite (wbytes_inside _ a2) by lia. reflexivity.
    + rewrite (wbytes_inside _ a2) by lia. rewrite (wbytes_inside _ a1) by lia.
      rewrite (wbytes_inside _ a1) by lia. rewrite (wbytes_inside _ a2) by lia. reflexivity.
  - destruct (Z_le_dec a2 (bv_unsigned x)) as [L2|L2]; [destruct (Z_lt_dec (bv_unsigned x) (a2 + Z.of_nat (length bs2))) as [R2|R2]|].
    + rewrite (wbytes_inside _ a1 bs1) by lia. apply wbytes_indep; lia.
    + rewrite (wbytes_inside _ a2) by lia. rewrite (wbytes_inside _ a1) by lia.
      rewrite (wbytes_inside _ a1) by lia. rewrite (wbytes_inside _ a2) by lia. reflexivity.
    + rewrite (wbytes_inside _ a2) by lia. rewrite (wbytes_inside _ a1) by lia.
      rewrite (wbytes_inside _ a1) by lia. rewrite (wbytes_inside _ a2) by lia. reflexivity.
Qed.

Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R q |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R' ?r] => rewrite (H r) by reflexivity
  end.
Local Ltac pickr k :=
  lazymatch k with
  | 0 => left | 1 => right; left | 2 => right; right; left | 3 => do 3 right; left | 4 => do 4 right; left
  | 5 => do 5 right; left | 6 => do 6 right; left | 7 => do 7 right
  end.
Local Ltac mfr k :=
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto6a.ib_mframe_w; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; [lia | lia | intros ? ?; pickr k; lia].
Local Ltac fsl Hfr :=
  apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.ib_fslot _ _); [exact Hfr | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].

(* a Prop lia does not look into (as IbA_Sto8a) *)
Definition hd7 (P : Prop) : Prop := P.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Room.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v). Local Abbreviation CP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v). Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v).

  Lemma dk_trip_room : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistCopy6a.DKH v b I0 R M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = 0 ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistCopy1a.dk_M) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_DistCopy0p.dc_body b with
         | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOk _ _ b2 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistCopy6a.dk_post v b b2 M R' M' pc'
         | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOut _ b2 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_arm_post v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOut unit b2) M R' M' pc'
         end.
  Proof using C FP.
    intros b I0 R M [HM HF H17 H28 HV H22 C92 C96 G18 G20 C272 HD] L0.
    pose proof HD as (HL & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    pose proof (bx_W8 v C) as W8. pose proof (bx_o_S v C) as OS.
    assert (CST : IB_CSTK = 16384) by reflexivity.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (P47 : CP + 48 <= 2 ^ 47) by (clear - Am_P CC1; unfold amem_rng, SHB, HIGHMEM_LO in Am_P; lia).
    assert (W47 : W + WN <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    assert (AmF : amem_rng FA 504) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSC : hd7 (S + 7176 <= CP \/ CP + 48 <= S)) by exact (bx_d_SC v C).
    assert (DCW : hd7 (CP + 48 <= W \/ W + WN <= CP)) by exact (bx_d_CW v C).
    assert (DSW : hd7 (S + 7176 <= W \/ W + WN <= S)) by exact (bx_d_SW v C).
    assert (DSF : S + 7176 <= FA \/ FA + 504 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DCF : hd7 (CP + 48 <= FA \/ FA + 504 <= CP)).
    { unfold hd7. assert (P : forall x, CP <= x < CP + 48 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sC v C x Hx))) as H. lia. }
      pose proof (ptw_iv CP 48 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DWF : hd7 (W + WN <= FA \/ FA + 504 <= W)).
    { unfold hd7. assert (P : forall x, W <= x < W + WN -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sW v C x Hx))) as H. lia. }
      pose proof (ptw_iv W WN FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DCs : hd7 (CSP <= CP \/ CP + 48 <= CSP - 8)).
    { unfold hd7. assert (P : forall x, CP <= x < CP + 48 -> ~ (CSP - 16384 <= x < CSP - 16384 + 16384)).
      { intros x Hx. pose proof (proj1 (bx_d_sC v C x Hx)) as H. lia. }
      pose proof (ptw_iv CP 48 (CSP - 16384) 16384 ltac:(lia) ltac:(lia) P). lia. }
    assert (DWs : hd7 (CSP <= W \/ W + WN <= CSP - 8)).
    { unfold hd7. assert (P : forall x, W <= x < W + WN -> ~ (CSP - 16384 <= x < CSP - 16384 + 16384)).
      { intros x Hx. pose proof (proj1 (bx_d_sW v C x Hx)) as H. lia. }
      pose proof (ptw_iv W WN (CSP - 16384) 16384 ltac:(lia) ltac:(lia) P). lia. }
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    rewrite L0 in H22.
    set (ws := is_wsize (w_s (b_w b))) in *.
    pose proof (bm_sh _ _ _ _ HM) as (G1s & G2s & ZS & ZZ & Zc & Zw & _ & _ & _ & _ & _ & _ & Stk).
    pose proof (bm_wsize _ _ _ _ HM) as Cws. pose proof (bm_window _ _ _ _ HM) as CW.
    pose proof (bm_win _ _ _ _ HM) as Swin.
    assert (Ho : is_offset (w_s (b_w b)) <= ws) by (subst ws; destruct (_ <? _); lia).
    (* put from its cell (both: the trip starts at MATCH's head) *)
    pose proof (bm_put _ _ _ _ HM) as Cput.
    destruct (dk_enter RNG M R FA (W + ir_put (w_r (b_w b))) F9 ltac:(lia) ltac:(lia) Cput (fp_frame472 v RNG FP C))
      as (R0 & MS0 & R0_19 & FR0).
    (* ROOM's flush to out()'s entry *)
    destruct (dk_room RNG M R0 FA S W ws CP ltac:(rewrite FR0 by reflexivity; exact F9) ltac:(lia) ltac:(lia) CS3
                ltac:(lia) ltac:(lia) ltac:(lia) DSF Am_S AmF ZS H22
                ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr)
                ltac:(fsl Hfr) CW Cws
                ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); lia)
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
      as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_1 & R1_22 & FR1).
    set (Mpre := wbytes (wbytes M (zw (S + 76)) (Z_to_le_bytes 4 ws)) (zw (FA + 376)) (Z_to_le_bytes 8 ws)) in *.
    set (Mb := wbytes M (zw (FA + 376)) (Z_to_le_bytes 8 ws)).
    assert (SW : forall x, Mpre x = wbytes Mb (zw (S + 76)) (Z_to_le_bytes 4 ws) x).
    { intros x. subst Mpre Mb. apply wbytes_swap; rewrite ?length_Z_to_le_bytes; lia. }
    assert (CwX : forall a n vv, cell s6a_segs M a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                  (a + Z.of_nat n <= S + 76 \/ S + 80 <= a) -> (a + Z.of_nat n <= FA + 376 \/ FA + 384 <= a) ->
                  cell s6a_segs Mpre a n vv).
    { intros a n vv Hc H1 H2 H3 H4. subst Mpre.
      apply cell_write_other; [apply cell_write_other; [exact Hc | ..] | ..];
        rewrite ?length_Z_to_le_bytes; lia. }
    assert (A1 : agree_out [(S + 76, 4); (FA + 376, 8)] M Mpre).
    { intros x Hx. cbn [in_franges] in Hx. subst Mpre.
      rewrite (wbytes_inside _ (FA + 376)), (wbytes_inside _ (S + 76));
        rewrite ?length_Z_to_le_bytes; try reflexivity; lia. }
    assert (RET : ret_ok (zw dk_OR)) by exact dk_OR_ret.
    destruct (bm_ctx _ _ _ _ HM) as (Cinp & Cinn & Csrv & Ctot & Ccal & Cstp & Chh).
    assert (Zw0 : shz0 s6a_segs M W WN) by (apply shz_shz0; [lia | lia | exact W8 | exact Zw]).
    assert (ShS : forall y, shadow_of W <= y < shadow_of W + Z.of_nat (nshz W WN) -> ~ (S + 76 <= y < S + 80)).
    { intros y Hy Hin. apply (no_shadow_in S 7176 W WN y Am_S Am_W ltac:(lia) ltac:(lia) Hy). }
    assert (ShC : forall y, shadow_of CP <= y < shadow_of CP + Z.of_nat (nshz CP 48) -> ~ (S + 76 <= y < S + 80)).
    { intros y Hy Hin. apply (no_shadow_in S 7176 CP 48 y Am_S Am_P ltac:(lia) ltac:(lia) Hy). }
    assert (ShSf : forall y, shadow_of W <= y < shadow_of W + Z.of_nat (nshz W WN) -> ~ (FA + 376 <= y < FA + 384)).
    { intros y Hy Hin. apply (no_shadow_in FA 504 W WN y AmF Am_W ltac:(lia) ltac:(lia) Hy). }
    assert (ShCf : forall y, shadow_of CP <= y < shadow_of CP + Z.of_nat (nshz CP 48) -> ~ (FA + 376 <= y < FA + 384)).
    { intros y Hy Hin. apply (no_shadow_in FA 504 CP 48 y AmF Am_P ltac:(lia) ltac:(lia) Hy). }
    (* the shadow ranges out()'s run checks, apart from its writes *)
    assert (Sc : forall y, shadow_of CP <= y < shadow_of CP + Z.of_nat (nshz CP 48) ->
                  ~ (CSP - 16384 <= y < CSP - 16384 + 16384) /\ ~ (CP <= y < CP + 48)).
    { intros y Hy. split.
      - intros Hin. apply (ShadowSym.shadow_rng_apart (CSP - 16384) 16384 CP 48 Am_C Am_P ltac:(lia) y Hy). left. exact Hin.
      - intros Hin. apply (ShadowSym.shadow_rng_apart CP 48 CP 48 Am_P Am_P ltac:(lia) y Hy). left. exact Hin. }
    assert (Swp' : forall y, shadow_of W <= y < shadow_of W + Z.of_nat (nshz W WN) ->
                  ~ (CSP - 16384 <= y < CSP - 16384 + 16384) /\ ~ (CP <= y < CP + 48)).
    { intros y Hy. split.
      - intros Hin. apply (ShadowSym.shadow_rng_apart (CSP - 16384) 16384 W WN Am_C Am_W ltac:(lia) y Hy). left. exact Hin.
      - intros Hin. apply (ShadowSym.shadow_rng_apart CP 48 W WN Am_P Am_W ltac:(lia) y Hy). left. exact Hin. }
    pose proof (nshz_pos CP 48 ltac:(lia) ltac:(lia)) as NC. pose proof (nshz_pos W WN ltac:(lia) ltac:(lia)) as NW.
    assert (D4' : hd7 (shadow_of CP + Z.of_nat (nshz CP 48) <= CSP - 8 \/ CSP <= shadow_of CP)). unfold hd7.
    { pose proof (ptw_iv (shadow_of CP) (Z.of_nat (nshz CP 48)) (CSP - 16384) 16384 ltac:(lia) ltac:(lia)
                    (fun y Hy => proj1 (Sc y Hy))). lia. }
    assert (D5' : hd7 (shadow_of CP + Z.of_nat (nshz CP 48) <= CP \/ CP + 48 <= shadow_of CP)). unfold hd7.
    { pose proof (ptw_iv (shadow_of CP) (Z.of_nat (nshz CP 48)) CP 48 ltac:(lia) ltac:(lia)
                    (fun y Hy => proj2 (Sc y Hy))). lia. }
    assert (D6' : hd7 (shadow_of W + Z.of_nat (nshz W WN) <= CSP - 8 \/ CSP <= shadow_of W)). unfold hd7.
    { pose proof (ptw_iv (shadow_of W) (Z.of_nat (nshz W WN)) (CSP - 16384) 16384 ltac:(lia) ltac:(lia)
                    (fun y Hy => proj1 (Swp' y Hy))). lia. }
    assert (D7' : hd7 (shadow_of W + Z.of_nat (nshz W WN) <= CP \/ CP + 48 <= shadow_of W)). unfold hd7.
    { pose proof (ptw_iv (shadow_of W) (Z.of_nat (nshz W WN)) CP 48 ltac:(lia) ltac:(lia)
                    (fun y Hy => proj2 (Swp' y Hy))). lia. }
    (* out(out_desc, window, wsize) *)
    destruct (ib_out_run RNG Mpre R1 CSP CP W ws W WN (is_window (w_s (b_w b))) (b_o b) (zw dk_OR)
                R1_10 R1_11 R1_12 R1_1 RET ltac:(keepr; exact F2) ltac:(lia) CC3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) CC'3 D12 ltac:(unfold DslZlib.IB_OUT_MAX in *; lia) D14 ltac:(intros j Hj; apply D11; lia)
                ltac:(apply CwX; [exact Ctot | lia | lia | unfold hd7 in DSC; lia | unfold hd7 in DCF; lia])
                ltac:(apply CwX; [exact Ccal | lia | lia | unfold hd7 in DSC; lia | unfold hd7 in DCF; lia])
                ltac:(apply CwX; [exact Cstp | lia | lia | unfold hd7 in DSC; lia | unfold hd7 in DCF; lia])
                ltac:(apply CwX; [exact Chh | lia | lia | unfold hd7 in DSC; lia | unfold hd7 in DCF; lia])
                ltac:(intros j Hj; apply CwX; [apply Swin; lia | lia | lia | unfold hd7 in DSW; lia | unfold hd7 in DWF; lia])
                ltac:(apply CwX; [exact G1s | unfold A_SHGOT; lia | unfold A_SHGOT; lia | unfold A_SHGOT; lia
                                 | unfold A_SHGOT; lia])
                ltac:(apply CwX; [exact G2s | unfold A_SHVAR; lia | unfold A_SHVAR; lia | unfold A_SHVAR; lia
                                 | unfold A_SHVAR; lia])
                ltac:(eapply shz0_agree; [exact A1 | intros y Hy Hin; cbn [in_franges] in Hin;
                                          destruct Hin as [Hin|[Hin|[]]]; [exact (ShC y Hy ltac:(lia)) | exact (ShCf y Hy ltac:(lia))]
                                         | exact Zc])
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(eapply shz0_agree; [exact A1 | intros y Hy Hin; cbn [in_franges] in Hin;
                                          destruct Hin as [Hin|[Hin|[]]]; [exact (ShS y Hy ltac:(lia)) | exact (ShSf y Hy ltac:(lia))]
                                         | exact Zw0])
                DCs ltac:(unfold hd7 in DWs; lia) ltac:(unfold hd7 in DCW; lia) D4' D5' D6' D7'
                ltac:(intros x Hx; subst Mpre; apply wbytes_grows, wbytes_grows, (bm_map_cs _ _ _ _ HM); lia)
                ltac:(intros x Hx; subst Mpre; apply wbytes_grows, wbytes_grows, (bm_map_C _ _ _ _ HM); lia)
                (fp_cstk16 v RNG FP C) (fp_CP v RNG FP) (fp_img v RNG FP) (fp_shCP v RNG FP C)
                (fp_W v RNG FP) (fp_shW v RNG FP))
      as (R2 & M2 & MS2 & R2_10 & R2_2 & FR2 & Ct2 & Cc2 & Cs2 & Ch2 & G2 & E2).
    cbv zeta in R2_10, Ct2, Cc2, Cs2, Ch2.
    set (o' := fst (ZArmsGen.ib_out (b_o b) (arr_slice (is_window (w_s (b_w b))) 0 ws))) in *.
    pose proof (ibmem_f400 v _ I0 M ws C (ibmem_bput_self v b I0 M HM)) as HMb.
    fold Mb in HMb.
    pose proof (ibmem_room v C b (ir_put (w_r (b_w b))) I0 Mb M2 o' HMb ltac:(lia)
                  ltac:(intros x Hx; apply G2; rewrite SW; exact Hx)
                  ltac:(intros x X1 X2 X3; rewrite (E2 x X1 X2 X3); apply SW)
                  Ct2 Cc2 Cs2 Ch2) as HM2.
    assert (MF2 : ib_mframe v M M2).
    { split; [intros x Hx; apply G2; subst Mpre; apply wbytes_grows, wbytes_grows, Hx|].
      intros x X1 X2 X3 X4 X5 X6 X7 X8.
      rewrite E2 by (intros H; first [apply X3; unfold IB_CSTK in *; lia | apply X7; left; lia | apply X7; right; exact H]).
      apply A1. cbn [in_franges]. lia. }
    assert (A2 : agree_out [(S + 76, 4); (FA + 376, 8); (CSP - 8, 8); (CP + 16, 20); (CP + 40, 8)] M M2).
    { intros x Hx. cbn [in_franges] in Hx. rewrite E2 by lia. apply A1. cbn [in_franges]. lia. }
    pose proof (bx_d_fC v C) as DfC. unfold IB_CSTK in DfC.
    assert (C2 : forall a n vv, cell s6a_segs M a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                 ((S <= a /\ a + Z.of_nat n <= S + 7176 /\ (a + Z.of_nat n <= S + 76 \/ S + 80 <= a))
                  \/ (FA <= a /\ a + Z.of_nat n <= FA + 376)
                  \/ (FA + 384 <= a /\ a + Z.of_nat n <= FA + 504 /\ a + Z.of_nat n <= bc_sp v)) ->
                 cell s6a_segs M2 a n vv).
    { intros a n vv Hc H1 H2 H3. eapply cell_agree_out; [exact A2 | | lia | lia | exact Hc].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold hd7 in DSC, DCF.
      assert (NCs : ~ (CSP - 8 <= x < CSP)).
      { destruct H3 as [H3|[H3|H3]].
        - pose proof (proj1 (bx_d_sS v C x ltac:(lia))) as N. unfold IB_CSTK in N. lia.
        - lia.
        - lia. }
      destruct H3 as [H3|[H3|H3]]; lia. }
    assert (R2_9 : getr R2 9 = zw FA) by (keepr; exact F9).
    assert (C472 : cell s6a_segs M2 (FA + 472) 8 (NF + 32))
      by (apply C2; [fsl Hfr | lia | cbn; lia | right; right; cbn; lia]).
    assert (A3 : agree_out [(CSP - 8, 8); (CP + 16, 20); (CP + 40, 8)] Mpre M2)
      by (intros x Hx; cbn [in_franges] in Hx; apply E2; lia).
    assert (C400 : cell s6a_segs M2 (FA + 376) 8 ws).
    { eapply cell_agree_out; [exact A3 | | lia | lia |].
      - intros x Hx Hin. cbn [in_franges] in Hin. unfold hd7 in DCF. cbn in Hx. lia.
      - subst Mpre. apply cell_write_same; lia. }
    rewrite dc_body_eq, (room_flush b L0). cbv zeta. fold ws. fold o'.
    destruct (snd (ZArmsGen.ib_out (b_o b) (arr_slice (is_window (w_s (b_w b))) 0 ws))) eqn:Est;
      try rewrite Est in R2_10; cbv beta iota.
    - (* out() said stop: inf_leave *)
      destruct (dk_or_stop RNG M2 R2 FA NF 1 R2_10 ltac:(lia) ltac:(lia) R2_9 ltac:(lia) ltac:(lia) C472
                  (fp_frame472 v RNG FP C))
        as (R3 & MS3 & R3_10 & R3_18 & R3_17 & FR3).
      exists R3, M2, pcb_leave.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0
                       (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)))|].
      unfold ib_arm_post.
      split; [exact MF2|]. split; [reflexivity|].
      split; [exists I0, (ir_put (w_r (b_w b))); exact (ibmem_ret v _ _ _ I0 _ Z_BUF_ERROR HM2)|].
      split; [unfold IBFIX; keepr; rewrite R2_2; keepr; split; [reflexivity | exact (proj2 HF)]|].
      split.
      { unfold IBVARSL, room_w. cbn [b_w set_ret w_r wset_r irset_ret irset_left irset_put ir_have].
        split; [keepr; exact (proj2 (proj2 HV)) | exact R3_17]. }
      cbn [b_w set_ret room_w w_r wset_r irset_ret irset_left irset_put ir_left ir_ret].
      split; [exact C400|].
      split; [exact R3_10 | exact R3_18].
    - (* out() went on: path A with left = wsize *)
      destruct (dk_or_go RNG M2 R2 FA NF R2_10 R2_9 ltac:(lia) ltac:(lia) C472 (fp_frame472 v RNG FP C))
        as (R3 & MS3 & R3_17 & R3_28 & FR3).
      set (b' := mkB (room_w (b_w b)) (b_i b) o').
      assert (HR' : ROOM ZArmsGen.ib_out b = BOk unit tt b')
        by (rewrite (room_flush b L0); cbv zeta; fold ws; fold o'; rewrite Est; reflexivity).
      destruct (di_room v b b' HD L0 HR') as (HD' & _ & _).
      assert (Ew : is_wsize (w_s (b_w b')) = ws) by reflexivity.
      assert (Eo : is_offset (w_s (b_w b')) = is_offset (w_s (b_w b))) by reflexivity.
      assert (El : ir_left (w_r (b_w b')) = ws) by reflexivity.
      assert (Ep : ir_put (w_r (b_w b')) = 0) by reflexivity.
      assert (Elen : is_length (w_s (b_w b')) = is_length (w_s (b_w b))) by reflexivity.
      destruct (mct_cases v b' HD' ltac:(rewrite El; lia)) as [(A & EA) | (B & EB)].
      2:{ exfalso. rewrite El, Ew, Eo in B. lia. }
      rewrite EA.
      set (fr := ir_put (w_r (b_w b')) + (is_wsize (w_s (b_w b')) - is_offset (w_s (b_w b')))) in *.
      set (cp := Z.min (ir_left (w_r (b_w b')) - (is_wsize (w_s (b_w b')) - is_offset (w_s (b_w b'))))
                       (is_length (w_s (b_w b')))) in *.
      assert (Ecp : cp = Z.min (ws - (ws - is_offset (w_s (b_w b)))) (is_length (w_s (b_w b))))
        by (subst cp; rewrite El, Ew, Eo, Elen; reflexivity).
      pose proof (bm_fr _ _ _ _ HM2) as Hfr2. pose proof (bm_sh _ _ _ _ HM2) as (_ & _ & ZS2 & _).
      assert (W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M2 x <> None)
        by (intros x Hx; apply G2; subst Mpre; apply wbytes_grows, wbytes_grows, (bm_map_S _ _ _ _ HM); lia).
      assert (W376 : forall x : word, FA + 376 <= bv_unsigned x < FA + 384 -> M2 x <> None)
        by (intros x Hx; apply G2; subst Mpre; apply wbytes_grows, wbytes_grows, (bm_map_f _ _ _ _ HM); lia).
      assert (HF3 : IBFIX v R3).
      { unfold IBFIX. keepr. rewrite R2_2. keepr. pose proof HF as HF'. unfold IBFIX in HF'.
        destruct HF' as (_ & HF'). split; [reflexivity | exact HF']. }
      pose proof HF3 as (F2' & F8' & F9' & F23' & F3' & F4').
      assert (R3_22 : getr R3 19 = zw W) by (keepr; exact R1_22).
      destruct (dk_pathA M2 R3 FA S W ws (is_offset (w_s (b_w b))) (is_length (w_s (b_w b))) ws RNG
                  F9' R3_22 ltac:(keepr; exact G18) ltac:(keepr; exact G20)
                  ltac:(lia) ltac:(lia) CS3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  DSF Am_S AmF ZS2 ltac:(fsl Hfr2) ltac:(fsl Hfr2) C400
                  ltac:(apply C2; [exact C272 | lia | lia | right; left; cbn; lia])
                  ltac:(fsl Hfr2)
                  ltac:(apply C2; [exact Cws | lia | lia | left; cbn; lia])
                  ltac:(apply C2; [exact C96 | lia | lia | left; cbn; lia])
                  ltac:(apply C2; [exact C92 | lia | lia | left; cbn; lia])
                  W92 W376 (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) ltac:(lia))
        as (R4 & MS4 & R4_10 & R4_12 & R4_13 & FR4).
      rewrite <- Ecp in MS4, R4_13. unfold dkp_mem in MS4.
      pose proof (ibmem_f400 v _ I0 _ (ws - cp) C
                    (ibmem_lenst v C (bput b' (ir_put (w_r (b_w b))))
                       (setput (dk_w1 (b_w b') cp) (ir_put (w_r (b_w b))))
                       I0 M2 (is_length (w_s (b_w b)) - cp) HM2 eq_refl eq_refl eq_refl eq_refl eq_refl)) as HM4.
      set (Ml := wbytes M2 (zw (S + 108)) (Z_to_le_bytes 4 (is_length (w_s (b_w b)) - cp))) in *.
      set (M4 := wbytes Ml (zw (FA + 376)) (Z_to_le_bytes 8 (ws - cp))) in *.
      assert (Cw4 : forall a n vv, cell s6a_segs M2 a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                    (a + Z.of_nat n <= S + 108 \/ S + 112 <= a) -> (a + Z.of_nat n <= FA + 376 \/ FA + 384 <= a) ->
                    cell s6a_segs M4 a n vv).
      { intros a n vv Hc' H1 H2 H3 H4. subst M4 Ml.
        apply cell_write_other; [apply cell_write_other; [exact Hc' | ..] | ..]; rewrite ?length_Z_to_le_bytes; lia. }
      assert (MF4 : ib_mframe v M2 M4)
        by (apply (ib_mframe_trans v M2 Ml M4); [subst Ml; mfr 3 | subst M4; mfr 0]).
      destruct (dk_rest v C RNG FP b' (ir_put (w_r (b_w b))) I0 R4 M4 fr cp
                  (ws - is_offset (w_s (b_w b))) 0 HM4
                  ltac:(unfold IBFIX; rewrite !FR4 by reflexivity; exact HF3)
                  ltac:(rewrite FR4 by reflexivity; exact R3_17)
                  ltac:(rewrite FR4 by reflexivity; exact R3_28)
                  ltac:(unfold IBVARS3S; keepr; exact HV)
                  HD' ltac:(rewrite Ep, Z.add_0_r; exact R4_10)
                  ltac:(rewrite Ep, Z.add_0_r; keepr; exact R1_22)
                  ltac:(rewrite Z.sub_0_r; exact R4_12) R4_13
                  ltac:(keepr; exact G20)
                  ltac:(rewrite Elen; subst M4 Ml; apply cell_write_other; [apply cell_write_same; lia | ..];
                        rewrite ?length_Z_to_le_bytes; lia)
                  ltac:(apply Cw4; [apply C2; [exact C96 | lia | lia | left; cbn; lia] | lia | cbn; lia | cbn; lia
                                   | cbn; lia])
                  ltac:(apply Cw4; [apply C2; [exact C272 | lia | lia | right; left; cbn; lia] | lia | cbn; lia
                                   | cbn; lia | cbn; lia])
                  ltac:(rewrite El; subst M4; apply cell_write_same; lia)
                  ltac:(lia) ltac:(lia) ltac:(subst fr; rewrite Ep, Ew, Eo; lia) ltac:(rewrite El; lia)
                  ltac:(rewrite Elen; lia) ltac:(subst fr; rewrite Ep, Ew, Eo; lia) ltac:(subst fr; rewrite Ep, Ew, Eo; lia))
        as (R5 & M5 & pc5 & MS5 & MF5 & Post).
      exists R5, M5, pc5.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0
                       (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2
                          (mstepsF_trans s6a_segs RNG _ _ _ MS3 (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5)))))|].
      split; [exact (ib_mframe_trans v _ _ _ MF2 (ib_mframe_trans v _ _ _ MF4 MF5)) | exact Post].
  Qed.
End Room.
End FXG.
