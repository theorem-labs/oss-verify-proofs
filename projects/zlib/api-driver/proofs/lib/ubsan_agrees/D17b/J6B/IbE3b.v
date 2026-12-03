(* E24b E3, IbE3b (       ): E3's first half, the walk's context [IbCtx6.ibctx] for the call's values (IbE3S.ib_cv),
   from inflateBack_stmtU's premises (only those it reads); [E0] / [N0] are the two empty-buffer premises
   (            's              ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZiStmtDU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiBackStmtDU ZiBackRepU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require LibRepP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require IbCtx6 IbE3S IbE3a.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

(* a fact kept out of lia's sight until a goal names it *)
Definition hid (P : Prop) : Prop := P.

Lemma zbX_strm : forall L pv cp w ist x, pv <= x < pv + 112 -> ZiBackStmtDU.zbX L pv cp w ist x.
Proof. intros. unfold ZiBackStmtDU.zbX, LibRepP.fp_strm. left. change (Z.of_N DslZlib.SIZEOF_z_stream) with 112. lia. Qed.
Lemma zbX_ctx : forall L pv cp w ist x, cp <= x < cp + 48 -> ZiBackStmtDU.zbX L pv cp w ist x.
Proof. intros. unfold ZiBackStmtDU.zbX, ZiBackStmtDU.IBC_SIZE. right; left. lia. Qed.
Lemma zbX_win : forall L pv cp w ist x, w <= x < w + 32768 -> ZiBackStmtDU.zbX L pv cp w ist x.
Proof. intros. unfold ZiBackStmtDU.zbX. right; right; left. change ZiBackStmtDU.WIN_U with 32768. lia. Qed.
Lemma zbX_blk : forall L pv cp w ist x, LibRepP.fp_blks L (LibInvD.inf_blks ist) x -> ZiBackStmtDU.zbX L pv cp w ist x.
Proof. intros. unfold ZiBackStmtDU.zbX. right; right; right. assumption. Qed.

Section E3b.
  Context {rc : runConstT}.

  (** the state's block: in the heap, below ATOP, 16-aligned, off the image, and the state's 7176 bytes in it *)
  Lemma e3_sblk : forall (st : PState) LB L (m : mem) ist S,
    ZRepU.grant_at L (is_self_blk ist) S ZiBackStmtDU.ISTATE_SIZE ->
    (forall b blk, In b (LibInvD.inf_blks ist) -> L b = Some blk -> In blk LB) -> RHEAP st LB m ->
    0 < S /\ S mod 16 = 0 /\ S + 7176 <= ATOP /\ (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S)
    /\ (forall x, S <= x < S + 7176 -> LibRepP.fp_blks L (LibInvD.inf_blks ist) x).
  Proof.
    intros st LB L m ist S (blk & Eb & ES & EN) LBin RH.
    assert (IB : In blk LB) by (apply (LBin (is_self_blk ist)); [unfold LibInvD.inf_blks; left; reflexivity | exact Eb]).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ RH IB) as (R1 & R2 & R3 & R4 & R5).
    unfold HookU.HOOK_HDR in ES. unfold ZiBackStmtDU.ISTATE_SIZE, SIZEOF_inflate_state in EN.
    split; [lia|].
    split; [rewrite ES; replace (blk_addr blk + 32) with (blk_addr blk + 2 * 16) by lia; rewrite Z_mod_plus_full; exact R2|].
    split; [lia|]. split; [destruct R5; [left | right]; lia|].
    intros x Hx. exists (is_self_blk ist), blk. split; [unfold LibInvD.inf_blks; left; reflexivity|].
    split; [exact Eb | lia].
  Qed.

  (** the window's block likewise *)
  Lemma e3_wblk : forall (st : PState) LB (m : mem) w, RHEAP st LB m ->
    (exists b, In b LB /\ blk_addr b <= w /\ w + ZiBackStmtDU.WIN_U <= blk_addr b + blk_size b) ->
    w + 32768 <= ATOP /\ (w + 32768 <= AddrU.img_lo \/ AddrU.img_hi <= w).
  Proof.
    intros st LB m w RH (b & IB & B1 & B2). change ZiBackStmtDU.WIN_U with 32768 in B2.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ RH IB) as (R1 & R2 & R3 & R4 & R5).
    split; [lia|]. destruct R5; [left | right]; lia.
  Qed.

  Lemma e3_ctx : forall (st : PState) (LB : list block) (L : N -> option block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv S w cp inp nin : Z) (ist : inflate_state) (in_null : bool) (bytes : list Z) (ic : ZArmsGen.ib_inst),
      ZRepU.grant_at L (is_self_blk ist) S ZiBackStmtDU.ISTATE_SIZE ->
      (forall b blk, In b (LibInvD.inf_blks ist) -> L b = Some blk -> In blk LB) -> RHEAP st LB m ->
      ATOP <= lo -> lo + ZiStmtDU.ZI_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> bv_unsigned ra mod 2 = 0 ->
      0 < pv -> pv mod 8 = 0 -> bv_unsigned sp <= pv -> pv + ZiStmtDU.ZSTRM_SIZE' <= ab ->
      (in_null = true <-> nin = 0) -> (in_null = true -> bytes = []) -> (in_null = false -> 0 < nin) ->
      ZiBackStmtDU.ib_in_n bytes ic < 2^31 -> zlength (snd ic) < 2^31 ->
      0 < w -> (exists b, In b LB /\ blk_addr b <= w /\ w + ZiBackStmtDU.WIN_U <= blk_addr b + blk_size b) ->
      0 < cp -> cp mod 8 = 0 -> bv_unsigned sp <= cp -> cp + ZiBackStmtDU.IBC_SIZE <= ab -> 0 < inp ->
      (pv + ZiStmtDU.ZSTRM_SIZE' <= cp \/ cp + ZiBackStmtDU.IBC_SIZE <= pv) ->
      (pv + ZiStmtDU.ZSTRM_SIZE' <= w \/ w + ZiBackStmtDU.WIN_U <= pv) ->
      (cp + ZiBackStmtDU.IBC_SIZE <= w \/ w + ZiBackStmtDU.WIN_U <= cp) ->
      (forall a, LibRepP.fp_blks L (LibInvD.inf_blks ist) a ->
         ~ LibRepP.fp_strm pv a /\ ~ (cp <= a < cp + ZiBackStmtDU.IBC_SIZE) /\ ~ (w <= a < w + ZiBackStmtDU.WIN_U)) ->
      (forall a, inp <= a < inp + zlength (snd ic) -> ~ ZiBackStmtDU.zbX L pv cp w ist a) ->
      (in_null = false -> forall a, nin <= a < nin + zlength bytes -> ~ ZiBackStmtDU.zbX L pv cp w ist a) ->
      (bv_unsigned sp <= inp \/ inp + zlength (snd ic) <= lo) -> inp + zlength (snd ic) < 2^63 ->
      (in_null = false -> (bv_unsigned sp <= nin \/ nin + zlength bytes <= lo) /\ nin + zlength bytes < 2^63) ->
      (* E0 / N0: the empty buffers' pointers *)
      (zlength (snd ic) = 0 -> ~ ZiBackStmtDU.zbX L pv cp w ist inp) ->
      (in_null = false -> bytes = [] -> ~ ZiBackStmtDU.zbX L pv cp w ist nin) ->
      IbCtx6.ibctx (IbE3S.ib_cv ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                      pv S w cp inp nin bytes ic).
  Proof.
    intros st LB L m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo ab pv S w cp inp nin ist in_null bytes ic
           GA LBin RH AL LS SA A47 SPm RAm PV0 PVm SPV PVA NULL NB NIN0 IN31 IC31 W0 WB CP0 CPm SPC CPA INP0
           DZC DZW DCW DFB DIN DNIN K1 K2 K3 E0 N0.
    pose proof (@ATOP_lo rc) as AT.
    destruct (e3_sblk st LB L m ist S GA LBin RH) as (S0 & Sm & SA' & SO & SF).
    destruct (e3_wblk st LB m w RH WB) as (WA & WO).
    unfold ZiStmtDU.ZI_STACK_U in LS. unfold ZiStmtDU.ZSTRM_SIZE' in PVA, DZC, DZW.
    unfold ZiBackStmtDU.IBC_SIZE in CPA, DZC, DCW, DFB. change ZiBackStmtDU.WIN_U with 32768 in DZW, DCW, DFB.
    unfold ZiBackStmtDU.ib_in_n in IN31.
    (* zlength here is Spec.Prelim's (as in IbE3S); ZIface's zlength_nonneg is about the other one *)
    assert (ZB : 0 <= zlength bytes) by (unfold zlength; lia).
    assert (ZI : 0 <= zlength (snd ic)) by (unfold zlength; lia).
    (* the next_in facts, both cases of in_null *)
    assert (HN : 0 <= nin /\ nin + zlength bytes < 2^63 /\ 0 <= zlength bytes < 2^31 /\ (0 < zlength bytes -> 0 < nin)
                 /\ (nin + zlength bytes <= lo \/ bv_unsigned sp <= nin)).
    { destruct in_null.
      - assert (E : nin = 0) by (apply NULL; reflexivity).
        assert (E' : zlength bytes = 0) by (rewrite (NB eq_refl); reflexivity). clear - E E' AT AL. lia.
      - destruct (K3 eq_refl) as [K3a K3b]. pose proof (NIN0 eq_refl) as Np.
        assert (zlength bytes < 2^31) by (clear - IN31 ZI; revert IN31; destruct (fst ic); intros IN31; lia).
        split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. destruct K3a; [right | left]; lia. }
    (* the next_in range apart from a range [X, X + k) of zbX *)
    assert (HNX : forall X k, 0 <= X -> 0 < k -> (forall x, X <= x < X + k -> ZiBackStmtDU.zbX L pv cp w ist x) ->
                  nin + zlength bytes <= X \/ X + k <= nin).
    { intros X k HX0 Hk HX. destruct in_null.
      - assert (E : nin = 0) by (apply NULL; reflexivity).
        assert (E' : zlength bytes = 0) by (rewrite (NB eq_refl); reflexivity). left. lia.
      - apply (IbE3a.apart_pw nin (zlength bytes) X k (ZiBackStmtDU.zbX L pv cp w ist)); [lia | exact Hk | exact HX | |].
        + intros Z0. apply N0; [reflexivity|]. apply length_zero_iff_nil. unfold zlength in Z0. lia.
        + exact (DNIN eq_refl). }
    (* in()'s range apart likewise *)
    assert (HIX : forall X k, 0 < k -> (forall x, X <= x < X + k -> ZiBackStmtDU.zbX L pv cp w ist x) ->
                  inp + zlength (snd ic) <= X \/ X + k <= inp).
    { intros X k Hk HX. exact (IbE3a.apart_pw inp (zlength (snd ic)) X k (ZiBackStmtDU.zbX L pv cp w ist) ZI Hk HX E0 DIN). }
    assert (HSW : S + 7176 <= w \/ w + 32768 <= S).
    { apply (IbE3a.apart_pw S 7176 w 32768 (fun x => w <= x < w + 32768)); [lia | lia | intros x Hx; exact Hx | |].
      - intros Z0. exfalso. lia.
      - intros x Hx. exact (proj2 (proj2 (DFB x (SF x Hx)))). }
    pose proof (HIX pv 112 ltac:(lia) (zbX_strm L pv cp w ist)) as HIZ.
    pose proof (HIX S 7176 ltac:(lia) (fun x Hx => zbX_blk L pv cp w ist x (SF x Hx))) as HIS.
    pose proof (HIX cp 48 ltac:(lia) (zbX_ctx L pv cp w ist)) as HIC.
    pose proof (HIX w 32768 ltac:(lia) (zbX_win L pv cp w ist)) as HIW.
    pose proof (HNX pv 112 ltac:(lia) ltac:(lia) (zbX_strm L pv cp w ist)) as HNZ.
    pose proof (HNX S 7176 ltac:(lia) ltac:(lia) (fun x Hx => zbX_blk L pv cp w ist x (SF x Hx))) as HNS.
    pose proof (HNX cp 48 ltac:(lia) ltac:(lia) (zbX_ctx L pv cp w ist)) as HNC.
    pose proof (HNX w 32768 ltac:(lia) ltac:(lia) (zbX_win L pv cp w ist)) as HNW.
    destruct HN as (N1 & N2 & N3 & N4 & N5).
    clear HIX HNX SF DFB DIN DNIN E0 N0 NULL NB NIN0 K3 GA LBin RH WB.
    (* every disjunction (and the implication) out of lia's sight; a goal that needs one names it *)
    change (hid (0 < zlength bytes -> 0 < nin)) in N4.
    repeat match goal with H : ?A \/ ?B |- _ => change (hid (A \/ B)) in H end.
    constructor;
      cbn [IbE3S.ib_cv IbCtx6.bc_sp IbCtx6.bc_R0 IbCtx6.bc_ZP IbCtx6.bc_S IbCtx6.bc_CP IbCtx6.bc_W IbCtx6.bc_WN
           IbCtx6.bc_NIN IbCtx6.bc_INP IbCtx6.bc_INN IbCtx6.bc_NN];
      try unfold IbCtx6.IB_FRAME; try change ZiBackStmtDU.WIN_U with 32768.
    - match goal with |- bv_unsigned ?g mod 2 = 0 => replace g with ra by reflexivity end. exact RAm.
    - lia.
    - lia.
    - lia.
    - lia.
    - lia.
    - right; lia.
    - left; lia.
    - right; lia.
    - left; lia.
    - right; lia.
    - exact DZC.
    - exact DZW.
    - left; lia.
    - exact HSW.
    - exact DCW.
    - lia.
    - unfold hid in K1. destruct K1; [right | left]; lia.
    - exact HIZ.
    - exact HIS.
    - exact HIC.
    - exact HIW.
    - lia.
    - lia.
    - exact SO.
    - exact WO.
    - unfold hid in N4. split; [lia|]. split; [lia|]. split; [lia|]. exact N4.
    - unfold hid in N5. destruct N5; [left | right]; lia.
    - exact HNZ.
    - exact HNS.
    - exact HNC.
    - exact HNW.
    - lia.
  Qed.
End E3b.
