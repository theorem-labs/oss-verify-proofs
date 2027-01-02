From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInv
  InfBackO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require SymExec DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbCb6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require Import IbEntA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require Import IbEntA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require Import IbEpiA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require Import IbLeaveA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma cell_mod64 : forall segs (Mm : word -> option byte) a v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell segs Mm a 8 v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell segs Mm a 8 (v mod 2 ^ 64).
Proof. intros segs Mm a v H. unfold cell in *. rewrite SymExec.Z_to_le_bytes_mod. exact H. Qed.

Lemma cell_unmod64 : forall segs (Mm : word -> option byte) a v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell segs Mm a 8 (v mod 2 ^ 64) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell segs Mm a 8 v.
Proof. intros segs Mm a v H. unfold cell in *. rewrite SymExec.Z_to_le_bytes_mod in H. exact H. Qed.


Lemma sh_client : forall P n X, 0 < n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng P n -> 17594333495296 <= X ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n) <= X /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n) <= 2147450880 + 2 ^ 44
  /\ 2147450880 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P.
Proof.
  intros P n X Hn HP HX. unfold amem_rng, SHB, HIGHMEM_LO in HP.
  assert (P0 : 0 <= P) by lia. assert (P47 : P + n <= 2 ^ 47) by lia.
  unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  assert (Q1 : P / 8 <= (P + n - 1) / 8) by (apply Z.div_le_mono; lia).
  assert (Q2 : (P + n - 1) / 8 < 2 ^ 44).
  { apply Z.div_lt_upper_bound; [lia|]. change (8 * 2 ^ 44) with (2 ^ 47). lia. }
  assert (Q0 : 0 <= P / 8) by (apply Z.div_pos; lia).
  rewrite Z2Nat.id by lia. lia.
Qed.


Lemma shz0_of_shz8 : forall (m : word -> option byte) P len, 0 <= P -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m P len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m P len.
Proof.
  intros m P len H0 HP HL Hl (r & Hr & Hb). unfold shz0. destruct Hr as [-> | (R1 & R2)].
  - rewrite shz_bytes_zero in Hb by lia. exact Hb.
  - exfalso. assert (E : (P + len - 1) mod 8 = 7) by (Z.div_mod_to_equations; lia). lia.
Qed.


Ltac dlia := first [ lia | match goal with D : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA.IbEntA3.hid _ |- _ => unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA.IbEntA3.hid in D; lia end ]. #[local] Ltac hlia D := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA.IbEntA3.hid in D; lia.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section LvF.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Hypothesis CSPe : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v).
  Hypothesis WN32 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v = 32768.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v). Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)). Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v).
  Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v). Local Abbreviation CP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v).
  Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v).

  Lemma lv_full : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (p I1 : Z) (R : bvmap 5 word) (Mm : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bput b p) I1 Mm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIX v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARSL v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_STREAM_END then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackO.bk_oinv b ->
    let b2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_leave OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_out b in
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_leave) Mm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA.IbEpiA.pcb_epi0) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b2)))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA.IbEntA2.nfsh NF) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw NF /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw NF
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 2; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 28; 29]%bv = false ->
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' ZP 8 (I1 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (ZP + 8) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (CP + 16) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_total (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_o b2))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (CP + 24) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_calls (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_o b2))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (CP + 32) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_stopped (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_o b2))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (CP + 40) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_o b2))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b2) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)
      /\ (forall x : word, ~ (FA - 16 <= bv_unsigned x < FA) -> ~ (CP + 16 <= bv_unsigned x < CP + 36) ->
            ~ (CP + 40 <= bv_unsigned x < CP + 48) -> ~ (ZP <= bv_unsigned x < ZP + 12) -> M' x = Mm x)
      /\ (forall x : word, Mm x <> None -> M' x <> None).
  Proof using C CSPe FP WN32.
    intros b p I1 R Mm HM HF HV CL R10 R18 OI b2.
    pose proof HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwn Min Mnext Mput Minr Mctx Minp Mzs Mtabs Mfr Msh MmF MmN MmZ MmS
                      MmW MmC MmCs Marr Mrt Minv Maw].
    cbn [bput bset_w b_w b_i b_o setput wset_r w_s w_c w_r irset_put ir_next ir_have ir_left ir_ret] in *.
    destruct Mfr as (FS & FSL).
    destruct Msh as (SG & SV & ShS & ShZ & ShC & ShW & _ & _ & _ & _ & _ & _ & _).
    destruct Mctx as (Ci & Cn & Cs' & Ct & Cc & Cst & Ch).
    destruct HF as (F2 & F8 & F9 & F23 & F3 & F4). unfold IBVARSL in HV. destruct HV as (HV24 & HV17).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CSP v C) as (CQ1 & CQ2 & CQ3). pose proof (bx_W8 v C) as W8.
    pose proof (bx_am v C) as (Am_C & Am_F0 & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (bx_d_ZC v C) as DZC. pose proof (bx_d_CW v C) as DCW. pose proof (bx_d_ZW v C) as DZW.
    pose proof (fa_of_bounds sp) as (Fa1 & Fa2).
    assert (Ei : AddrAU.img_hi = (addr! AddrAU.img_hi)) by reflexivity.
    rewrite WN32 in *. rewrite CSPe in *. unfold IB_SAVE, IB_CSTK, IB_NFR in *.
    pose proof (bx_d_NC v C) as DNC0. rewrite CSPe in DNC0. unfold IB_CSTK, IB_NFR in DNC0.
    hide_disj.

    assert (DCs : CP + 48 <= FA - 16384 \/ FA <= CP).
    { pose proof (iv_apart CP 48 (FA - 16384) 16384 ltac:(dlia) ltac:(dlia)
                    (fun x Hx => ltac:(pose proof (proj1 (bx_d_sC v C x Hx)); rewrite CSPe in *; unfold IB_CSTK in *; dlia))).
      dlia. }
    assert (DWs : W + 32768 <= FA - 16384 \/ FA <= W).
    { pose proof (iv_apart W 32768 (FA - 16384) 16384 ltac:(dlia) ltac:(dlia)
                    (fun x Hx => ltac:(pose proof (proj1 (bx_d_sW v C x ltac:(rewrite WN32; exact Hx))); rewrite CSPe in *; unfold IB_CSTK in *;
                                       dlia))).
      dlia. }
    assert (DZs : ZP + 112 <= FA - 16384 \/ FA <= ZP).
    { pose proof (iv_apart ZP 112 (FA - 16384) 16384 ltac:(dlia) ltac:(dlia)
                    (fun x Hx => ltac:(pose proof (proj1 (bx_d_sZ v C x Hx)); rewrite CSPe in *; unfold IB_CSTK in *; dlia))).
      dlia. }
    assert (DZN : ZP + 112 <= NF + 32 \/ NF + 40 <= ZP).
    { pose proof (iv_apart ZP 112 NF 64 ltac:(dlia) ltac:(dlia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (bx_d_sZ v C x Hx))); unfold IB_NFR in *; dlia))).
      dlia. }
    assert (DfC : CP + 48 <= FA \/ sp <= CP).
    { pose proof (iv_apart CP 48 FA (sp - FA) ltac:(dlia) ltac:(dlia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (bx_d_sC v C x Hx))); dlia))). dlia. }
    assert (DfZ : ZP + 112 <= FA \/ sp <= ZP).
    { pose proof (iv_apart ZP 112 FA (sp - FA) ltac:(dlia) ltac:(dlia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))); dlia))). dlia. }
    assert (DNC' : CP + 48 <= NF \/ NF + 64 <= CP).
    { pose proof (iv_apart CP 48 NF 64 ltac:(dlia) ltac:(dlia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (bx_d_sC v C x Hx))); unfold IB_NFR in *; dlia))). dlia. }
    hide_disj.

    assert (FSc : forall o c, In (o, c) (ib_fslots v) -> cell s6a_segs Mm (FA + o) 8 c) by exact FSL.
    unfold ib_fslots in FSc.
    pose proof (FSc 336 _ ltac:(cbn; repeat first [left; reflexivity | right])) as C336. pose proof (FSc 344 _ ltac:(cbn; repeat first [left; reflexivity | right])) as C344.
    pose proof (FSc 312 _ ltac:(cbn; repeat first [left; reflexivity | right])) as C312. pose proof (FSc 320 _ ltac:(cbn; repeat first [left; reflexivity | right])) as C320.
    pose proof (FSc 352 _ ltac:(cbn; repeat first [left; reflexivity | right])) as C352. pose proof (FSc 360 _ ltac:(cbn; repeat first [left; reflexivity | right])) as C360.
    pose proof (FSc 136 _ ltac:(cbn; repeat first [left; reflexivity | right])) as C136. pose proof (FSc 304 _ ltac:(cbn; repeat first [left; reflexivity | right])) as C304.
    pose proof (FSc 128 _ ltac:(cbn; repeat first [left; reflexivity | right])) as C128. pose proof (FSc 120 _ ltac:(cbn; repeat first [left; reflexivity | right])) as C120.
    pose proof (FSc 256 _ ltac:(cbn; repeat first [left; reflexivity | right])) as C256. pose proof (FSc 472 _ ltac:(cbn; repeat first [left; reflexivity | right])) as C472.
    pose proof (FSc 248 _ ltac:(cbn; repeat first [left; reflexivity | right])) as C248.
    clear FSc.

    pose proof (fp_frame472 v RNG FP C) as Rf. pose proof (fp_S v RNG FP) as Rs. pose proof (fp_shS v RNG FP C) as Rss.
    pose proof (fp_ZP v RNG FP) as Rz. pose proof (fp_shZP v RNG FP C) as Rzs.
    pose proof (fp_nfslot v RNG FP) as Rnx.

    destruct OI as (OW1 & OL & OTC & OH & OB & OLen & OSt & OEq & ORet). hide_disj.
    set (ws := is_wsize (w_s (b_w b))) in *. set (left := ir_left (w_r (b_w b))) in *.
    set (hv := ir_have (w_r (b_w b))) in *.
    assert (HV31 : 0 <= hv < 2 ^ 31).
    { pose proof (bx_NIN v C) as (NI1 & NI2 & NI3 & NI4). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
      destruct Minr as (H0 & [H1 | [(H1 & H2) | (H1 & H2)]]); dlia. }
    pose proof (cell_mod64 _ Mm _ _ Mnext) as Mnext'.
    assert (NXb : 0 <= (I1 + ir_next (w_r (b_w b))) mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; dlia).

    assert (TAIL : forall (R3 : bvmap 5 word) (M3 : word -> option byte),
              getr R3 9 = zw FA -> getr R3 12 = zw ZP -> getr R3 16 = zw (ZP + 8) -> getr R3 17 = zw (NF + 32) ->
              getr R3 23 = zw SHB -> getr R3 24 = zw hv ->
              cell s6a_segs M3 (FA + 248) 8 (shadow_of ZP) -> shz0 s6a_segs M3 ZP 112 ->
              cell s6a_segs M3 (NF + 32) 8 ((I1 + ir_next (w_r (b_w b))) mod 2 ^ 64) ->
              (forall x : word, ZP <= bv_unsigned x < ZP + 12 -> M3 x <> None) ->
              exists R4 M4, mstepsF s6a_segs RNG (mkst R3 (zw pcb_lvst) M3 s6a_rom) (mkst R4 (zw pcb_epi0) M4 s6a_rom)
                /\ (forall q, reg_in q [11]%bv = false -> getr R4 q = getr R3 q)
                /\ cell s6a_segs M4 ZP 8 (I1 + ir_next (w_r (b_w b))) /\ cell s6a_segs M4 (ZP + 8) 4 hv
                /\ agree_out [(ZP, 12)] M3 M4 /\ (forall x : word, M3 x <> None -> M4 x <> None)).
    { intros R3 M3 G9 G12 G16 G17 G23 G24 X248 XZ XN XW.
      destruct (lv_tail RNG M3 R3 FA ZP (NF + 32) _ hv G9 G12 G16 G17 G23 G24 ltac:(dlia) ltac:(dlia) ltac:(dlia)
                  ltac:(unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; dlia) CZ3 ltac:(dlia) ltac:(dlia) NXb HV31 ltac:(hlia DZN) Am_Z
                  X248 XZ XN XW Rf Rz Rnx Rzs)
        as (R4 & M4 & MS4 & FR4 & CZ0 & CZ8 & AG4 & G4).
      exists R4, M4. split; [exact MS4|]. split; [exact FR4|].
      split; [exact (cell_unmod64 _ M4 _ _ CZ0) | split; [exact CZ8 | split; [exact AG4 | exact G4]]]. }
    destruct (Z_lt_le_dec left ws) as [LT | GE].
    -
      destruct (lv_out RNG Mm R FA S CP W ws left F9 ltac:(dlia) ltac:(dlia) ltac:(dlia)
                  ltac:(unfold amem_rng, SHB, HIGHMEM_LO in Am_S; dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia)
                  C336 C344 CL C312 C320 C352 C360 ShS Mws Mwin Rf Rs Rss)
        as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_1 & R1_19 & FR1).
      destruct (OTC LT) as (OT & OC).
      assert (Zw : shz0 s6a_segs Mm W 32768).
      { apply (shz0_of_shz8 Mm W 32768); [dlia | | reflexivity | dlia | exact ShW].
        clear - W8. Z.div_mod_to_equations. dlia. }
      assert (IBM : DslZlib.IB_OUT_MAX < 2 ^ 61) by (vm_compute; reflexivity).

      pose proof (bx_CShi v C) as CShi. rewrite CSPe in CShi. unfold IB_CSTK in CShi.
      assert (SH : forall P n, 0 < n -> amem_rng P n ->
                shadow_of P + Z.of_nat (nshz P n) <= FA - 16384 /\ shadow_of P + Z.of_nat (nshz P n) <= 2147450880 + 2 ^ 44
                /\ 2147450880 <= shadow_of P).
      { intros P n Hn HP. apply sh_client; [exact Hn | exact HP |]. unfold HIGHMEM_LO in CShi. dlia. }
      pose proof (SH CP 48 ltac:(dlia) Am_P) as (SC1 & SC2 & SC3).
      pose proof (SH W 32768 ltac:(dlia) Am_W) as (SW1 & SW2 & SW3).
      assert (CPa : 0 <= CP /\ CP + 48 <= 2147450880 \/ 17594333495296 <= CP /\ CP + 48 <= 2 ^ 47)
        by (unfold amem_rng, SHB, HIGHMEM_LO in Am_P; exact Am_P).
      assert (Wa : 0 <= W /\ W + 32768 <= 2147450880 \/ 17594333495296 <= W /\ W + 32768 <= 2 ^ 47)
        by (unfold amem_rng, SHB, HIGHMEM_LO in Am_W; exact Am_W).
      assert (D4 : shadow_of CP + Z.of_nat (nshz CP 48) <= FA - 8 \/ FA <= shadow_of CP) by dlia.
      assert (D5 : shadow_of CP + Z.of_nat (nshz CP 48) <= CP \/ CP + 48 <= shadow_of CP) by dlia.
      assert (D6 : shadow_of W + Z.of_nat (nshz W 32768) <= FA - 8 \/ FA <= shadow_of W) by dlia.
      assert (D7 : shadow_of W + Z.of_nat (nshz W 32768) <= CP \/ CP + 48 <= shadow_of W) by dlia.
      hide_disj.
      pose proof (IbCb6a.ib_out_run RNG Mm R1 FA CP W (ws - left) W 32768 (is_window (w_s (b_w b))) (b_o b) (zw pcb_lvret) R1_10 R1_11 R1_12 R1_1) as APS1.
      specialize (APS1 ltac:(unfold pcb_lvret, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity)).
      specialize (APS1 ltac:(rewrite FR1 by reflexivity; exact F2)).
      specialize (APS1 ltac:(dlia)).
      specialize (APS1 CC3).
      specialize (APS1 ltac:(unfold amem_rng, SHB, HIGHMEM_LO in Am_P; dlia)).
      specialize (APS1 ltac:(dlia)).
      specialize (APS1 ltac:(unfold amem_rng, SHB, HIGHMEM_LO in Am_W; dlia)).
      specialize (APS1 ltac:(dlia)).
      specialize (APS1 ltac:(dlia)).
      specialize (APS1 ltac:(clear - Fa2; Z.div_mod_to_equations; dlia)).
      specialize (APS1 OT).
      specialize (APS1 ltac:(dlia)).
      specialize (APS1 OH).
      specialize (APS1 ltac:(intros j Hj; apply OB)).
      specialize (APS1 Ct).
      specialize (APS1 Cc).
      specialize (APS1 Cst).
      specialize (APS1 Ch).
      specialize (APS1 ltac:(intros i Hi; apply Mwn; dlia)).
      specialize (APS1 SG).
      specialize (APS1 SV).
      specialize (APS1 ShC).
      specialize (APS1 ltac:(dlia)).
      specialize (APS1 ltac:(dlia)).
      specialize (APS1 ltac:(unfold amem_rng, SHB, HIGHMEM_LO in Am_W; dlia)).
      specialize (APS1 ltac:(dlia)).
      specialize (APS1 ltac:(dlia)).
      specialize (APS1 Zw).
      specialize (APS1 ltac:(hlia DCs)).
      specialize (APS1 ltac:(hlia DWs)).
      specialize (APS1 ltac:(hlia DCW)).
      specialize (APS1 D4).
      specialize (APS1 D5).
      specialize (APS1 D6).
      specialize (APS1 D7).
      specialize (APS1 ltac:(intros x Hx; apply MmCs; dlia)).
      specialize (APS1 ltac:(intros x Hx; apply MmC; dlia)).
      specialize (APS1 ltac:(pose proof (fp_cstk16 v RNG FP C) as X; rewrite CSPe in X; exact X)).
      specialize (APS1 ltac:(exact (fp_CP v RNG FP))).
      specialize (APS1 ltac:(exact (fp_img v RNG FP))).
      specialize (APS1 ltac:(exact (fp_shCP v RNG FP C))).
      specialize (APS1 ltac:(pose proof (fp_W v RNG FP) as X; rewrite WN32 in X; exact X)).
      specialize (APS1 ltac:(pose proof (fp_shW v RNG FP) as X; rewrite WN32 in X; exact X)).
      destruct APS1 as (R2 & M2 & MS2 & R2_10 & R2_2 & FR2 & C16 & C24 & C32 & C40 & G2 & AG2).
      destruct (ZArmsGen.ib_out (b_o b) (arr_slice (is_window (w_s (b_w b))) 0 (ws - left))) as [o' stop] eqn:EO.
      cbn [fst snd] in R2_10, C16, C24, C32, C40.
      assert (AG2' : agree_out [(FA - 8, 8); (CP + 16, 20); (CP + 40, 8)] Mm M2).
      { intros x Hx. apply AG2; intros H; apply Hx; cbn [in_franges]; dlia. }
      pose proof (SH ZP 112 ltac:(dlia) Am_Z) as (SZ1 & SZ2 & SZ3).
      assert (ZPa : 0 <= ZP /\ ZP + 112 <= 2147450880 \/ 17594333495296 <= ZP /\ ZP + 112 <= 2 ^ 47)
        by (unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; exact Am_Z).
      assert (NFa : 0 <= NF /\ NF + 64 <= 2147450880 \/ 17594333495296 <= NF /\ NF + 64 <= 2 ^ 47)
        by (unfold amem_rng, SHB, HIGHMEM_LO in Am_N; exact Am_N).
      hide_disj.

      assert (TF : forall o c, cell s6a_segs Mm (FA + o) 8 c -> 0 <= o -> o + 8 <= 504 -> cell s6a_segs M2 (FA + o) 8 c).
      { intros o c X H1 H2. eapply cell_agree_out; [exact AG2' | | dlia | dlia | exact X].
        intros x Hx Hin; cbn [in_franges] in Hin; destruct Hin as [Hin|[Hin|[Hin|[]]]].
        3: hlia DfC. 2: hlia DfC. 1: dlia. }
      destruct (lv_back RNG M2 R2 FA ZP NF stop ltac:(rewrite FR2 by reflexivity; rewrite FR1 by reflexivity; exact F9)
                  R2_10 ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(hlia ZPa) ltac:(dlia) ltac:(dlia)
                  (TF _ _ C136 ltac:(dlia) ltac:(dlia)) (TF _ _ C304 ltac:(dlia) ltac:(dlia))
                  (TF _ _ C128 ltac:(dlia) ltac:(dlia)) (TF _ _ C120 ltac:(dlia) ltac:(dlia))
                  (TF _ _ C256 ltac:(dlia) ltac:(dlia)) (TF _ _ C472 ltac:(dlia) ltac:(dlia)) Rf)
        as (R3 & MS3 & R3_10 & R3_14 & R3_12 & R3_13 & R3_15 & R3_16 & R3_17 & FR3).

      pose proof (TAIL R3 M2) as APS2.
      specialize (APS2 ltac:(rewrite FR3, FR2, FR1 by reflexivity; exact F9)).
      specialize (APS2 R3_12).
      specialize (APS2 R3_16).
      specialize (APS2 R3_17).
      specialize (APS2 ltac:(rewrite FR3, FR2, FR1 by reflexivity; exact F23)).
      specialize (APS2 ltac:(rewrite FR3, FR2, FR1 by reflexivity; exact HV24)).
      specialize (APS2 (TF _ _ C248 ltac:(dlia) ltac:(dlia))).
      lazymatch type of APS2 with ?P -> _ => assert (APS2g : P) end.
      { eapply shz0_agree; [exact AG2' | | exact ShZ].
        intros x Hx Hin; cbn [in_franges] in Hin; destruct Hin as [Hin|[Hin|[Hin|[]]]].
        3: hlia CPa. 2: hlia CPa. 1: dlia. }
      specialize (APS2 APS2g). clear APS2g.
      lazymatch type of APS2 with ?P -> _ => assert (APS2h : P) end.
      { eapply cell_agree_out; [exact AG2' | | | | exact Mnext'].
        3: dlia. 2: dlia.
        1: (intros x Hx Hin; cbn [in_franges] in Hin; destruct Hin as [Hin|[Hin|[Hin|[]]]]).
        3: hlia DNC'. 2: hlia DNC'. 1: hlia DNC0. }
      specialize (APS2 APS2h). clear APS2h.
      specialize (APS2 ltac:(intros x Hx; apply G2, MmZ; dlia)).
      destruct APS2 as (R4 & M4 & MS4 & FR4 & CZ0 & CZ8 & AG4 & G4).
      exists R4, M4.
      split; [exact (mstepsF_trans _ _ _ _ _ MS1 (mstepsF_trans _ _ _ _ _ MS2 (mstepsF_trans _ _ _ _ _ MS3 MS4)))|].
      unfold b2, back_leave. cbv zeta. fold ws left.
      replace (left <? ws) with true by (symmetry; apply Z.ltb_lt; exact LT).
      rewrite EO. cbn [b_w b_i b_o w_r w_s set_ret wset_r irset_ret ir_ret].
      split.
      { rewrite FR4 by reflexivity. rewrite R3_10. destruct stop; cbn [andb];
          [rewrite FR2, FR1 by reflexivity; rewrite R18; reflexivity
          | rewrite FR2 by reflexivity; rewrite R1_19; exact R10]. }
      split; [rewrite FR4 by reflexivity; exact R3_13|].
      split; [rewrite FR4 by reflexivity; exact R3_14|].
      split; [rewrite FR4 by reflexivity; exact R3_15|].
      split.
      { intros q Hq. rewrite FR4, FR3, FR2, FR1; [reflexivity | ..];
          (eapply reg_in_sub; [| exact Hq]; reflexivity). }
      split; [rewrite FR4, FR3 by reflexivity; rewrite R2_2; rewrite F2; reflexivity|].
      split; [exact CZ0|]. split; [exact CZ8|].
      assert (TC : forall a w0 v0, cell s6a_segs M2 a w0 v0 -> CP + 16 <= a -> a + Z.of_nat w0 <= CP + 48 ->
                  cell s6a_segs M4 a w0 v0).
      { intros a w0 v0 X H1 H2. eapply cell_agree_out; [exact AG4 | | dlia | dlia | exact X].
        intros x Hx Hin. cbn [in_franges] in Hin. hlia DZC. }
      split; [exact (TC _ _ _ C16 ltac:(dlia) ltac:(cbn; dlia))|].
      split; [exact (TC _ _ _ C24 ltac:(dlia) ltac:(cbn; dlia))|].
      split; [exact (TC _ _ _ C32 ltac:(dlia) ltac:(cbn; dlia))|].
      split; [exact (TC _ _ _ C40 ltac:(dlia) ltac:(cbn; dlia))|].
      split; [reflexivity|]. split; [reflexivity|].
      split.
      { intros x X1 X2 X3 X4. rewrite (AG4 x) by (cbn [in_franges]; dlia). apply AG2; dlia. }
      intros x Hx. apply G4, G2, Hx.
    -
      destruct (lv_skip RNG Mm R FA S ZP NF ws left F9 ltac:(dlia) ltac:(dlia) ltac:(dlia)
                  ltac:(unfold amem_rng, SHB, HIGHMEM_LO in Am_S; dlia) ltac:(dlia)
                  ltac:(unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia) ltac:(dlia)
                  C336 C344 CL C136 C304 C128 C120 C256 ShS Mws Rf Rs Rss)
        as (R1 & MS1 & R1_14 & R1_12 & R1_13 & R1_15 & R1_16 & FR1).
      destruct (TAIL R1 Mm ltac:(rewrite FR1 by reflexivity; exact F9) R1_12 R1_16
                  ltac:(rewrite FR1 by reflexivity; exact HV17) ltac:(rewrite FR1 by reflexivity; exact F23)
                  ltac:(rewrite FR1 by reflexivity; exact HV24) C248 ShZ Mnext' ltac:(intros x Hx; apply MmZ; dlia))
        as (R4 & M4 & MS4 & FR4 & CZ0 & CZ8 & AG4 & G4).
      exists R4, M4.
      split; [exact (mstepsF_trans _ _ _ _ _ MS1 MS4)|].
      unfold b2, back_leave. cbv zeta. fold ws left.
      replace (left <? ws) with false by (symmetry; apply Z.ltb_ge; exact GE).
      split; [rewrite FR4, FR1 by reflexivity; exact R10|].
      split; [rewrite FR4 by reflexivity; exact R1_13|].
      split; [rewrite FR4 by reflexivity; exact R1_14|].
      split; [rewrite FR4 by reflexivity; exact R1_15|].
      split.
      { intros q Hq. rewrite FR4, FR1; [reflexivity | ..]; (eapply reg_in_sub; [| exact Hq]; reflexivity). }
      split; [rewrite FR4, FR1 by reflexivity; reflexivity|].
      split; [exact CZ0|]. split; [exact CZ8|].
      assert (TC : forall a w0 v0, cell s6a_segs Mm a w0 v0 -> CP + 16 <= a -> a + Z.of_nat w0 <= CP + 48 ->
                  cell s6a_segs M4 a w0 v0).
      { intros a w0 v0 X H1 H2. eapply cell_agree_out; [exact AG4 | | dlia | dlia | exact X].
        intros x Hx Hin. cbn [in_franges] in Hin. hlia DZC. }
      split; [exact (TC _ _ _ Ct ltac:(dlia) ltac:(cbn; dlia))|].
      split; [exact (TC _ _ _ Cc ltac:(dlia) ltac:(cbn; dlia))|].
      split; [exact (TC _ _ _ Cst ltac:(dlia) ltac:(cbn; dlia))|].
      split; [exact (TC _ _ _ Ch ltac:(dlia) ltac:(cbn; dlia))|].
      split; [reflexivity|]. split; [reflexivity|].
      split.
      { intros x X1 X2 X3 X4. apply AG4. cbn [in_franges]. dlia. }
      intros x Hx. apply G4, Hx.
  Qed.
End LvF.
End FXG.
