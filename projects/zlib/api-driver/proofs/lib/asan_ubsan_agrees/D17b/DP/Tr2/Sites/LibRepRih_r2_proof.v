(*                               for        (piece             ,            ,    ,    ): the PROOF of the     theme file
                                (         , md5                                 ) at the CONCRETE representation librepP of
   D17b/DP/Tr2/LibRepP.v (      md5         ). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepRih_r2_proof.
   Form:          's LibRepDef_r2_proof. Section = Tr2/LibRepP's Section LibRepP (Variables + its ten Hypotheses, word for word)
   PLUS the trep-level fact the 11-15 discharge used:
   - TREP_IHDR_CELLS : the statement of w2 D17b/DP/Sp/P_infpushO.v l.899-904 rih_cells_of_trep ("TREP_IHDR_CELLS"), whose
     trep was the CONCRETE ZtRepP.trep in 11-15 (a proved lemma there); Tr2/LibRepP leaves trep free, so here it is that
     statement over the Section's trep, named as 11-15 labels it. It is PROVED below at      's concrete
     D17b/DP/Tr2/Sp/ZtRepP.trep (      , md5         ; the 11-15 ZtRepP text with its From lines retargeted) as
     [rih_cells_of_trep], the 11-15 proof word for word (rih_buf / rih_cells -> the theme's rih_buf_r2 / rih_cells_r2), so the
     composition discharges TREP_IHDR_CELLS at trep := ZtRepP.trep with [rih_cells_of_trep].
   The 11-15 discharge of LR_RIH (P_infpushO.v l.2808-2814): rih_cells_of_trep at LibRepP.lux_trep, with ztinv's IHDR_VIEW
   (LibRepP.lux_ztinv, fifth conjunct) and the arena blocks' ranges (RMalloc_ifaceP.RHEAP_block_range_proof).
   Local copies (   ): In_lib_arena (      Tr2/Sp/PA_fr_lib), rih_hd_lookup_in, rih_ib_lookup_in, rih_buf_of_obuf
   (P_infpushO.v l.862, l.871, l.884).
   Print Assumptions LR_RIH_ok and rih_cells_of_trep: kernel primitives only (see the .DONE note). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD ZLiftFacts LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepRih_r2.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(**       Tr2/Sp/PA_fr_lib.In_lib_arena (11-15 P_fr_lib.v:126) *)
Lemma In_lib_arena : forall (b : block) LA, In b (lib_arena LA) -> In b LA.
Proof. intros b LA H. unfold lib_arena in H. rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app. left. exact H. Qed.

(** 11-15 P_infpushO.v l.862 *)
Lemma rih_hd_lookup_in : forall (l : list (Z * gz_header)) id g, NoDup (map fst l) -> In (id, g) l -> hd_lookup l id = g.
Proof.
  induction l as [|[i h] l IH]; intros id g ND IN; [destruct IN|]. cbn [map fst] in ND. inversion ND as [|? ? NI ND']; subst.
  cbn [hd_lookup]. destruct IN as [E|IN].
  - injection E as -> ->. rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NE]; [| apply IH; assumption].
    exfalso. apply (in_map fst) in IN. cbn [fst] in IN. first [exact (NI IN)| apply NI; apply elem_of_list_In; exact IN| apply NI; apply list_elem_of_In; exact IN| rewrite elem_of_list_In in NI; exact (NI IN)].
Qed.

(** 11-15 P_infpushO.v l.871 *)
Lemma rih_ib_lookup_in : forall (l : list (Z * ibufs)) id b, NoDup (map fst l) -> In (id, b) l -> ib_lookup l id = b.
Proof.
  induction l as [|[i h] l IH]; intros id b ND IN; [destruct IN|]. cbn [map fst] in ND. inversion ND as [|? ? NI ND']; subst.
  cbn [ib_lookup]. destruct IN as [E|IN].
  - injection E as -> ->. rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NE]; [| apply IH; assumption].
    exfalso. apply (in_map fst) in IN. cbn [fst] in IN. first [exact (NI IN)| apply NI; apply elem_of_list_In; exact IN| apply NI; apply list_elem_of_In; exact IN| rewrite elem_of_list_In in NI; exact (NI IN)].
Qed.

Section RihAtZtRepP.
  Context {rc : runConstT}.

  (** 11-15 P_infpushO.v l.884: a represented buffer (ZtRepP.obuf_cells) in a heap arena is a [rih_buf] *)
  Lemma rih_buf_of_obuf : forall m LA HA key l p cap,
    ZtRepP.obuf_cells m LA HA key (Some l) -> HA key = Some p -> cap = zlength l ->
    (forall b, In b (lib_arena LA) -> rblock_range (blk_addr b) (blk_size b)) ->
    rih_buf_r2 m (Some l) p cap.
  Proof.
    intros m LA HA key l p cap (q & Hq & IL & RW & Q0 & QB & QL & FB) Hp -> RB.
    rewrite Hp in Hq. injection Hq as <-.
    destruct IL as (blk & INb & Eq & Sz). pose proof (RB blk (LibRepP.pay_arena_sub _ _ INb)) as (R0 & R16 & Rn & RA & RI).
    unfold rih_buf_r2. refine (conj Q0 (conj _ (conj FB (conj eq_refl (conj _ (conj _ _)))))).
    - pose proof (rw_cells_bytes_at _ _ _ _ RW) as X. cbn [cells_bytes cbytes ZtRepP.zbytes] in X. rewrite app_nil_r in X. exact X.
    - unfold zlength. exact QL.
    - unfold zlength. Lia.lia.
    - unfold zlength. Lia.lia.
  Qed.

  (** 11-15 P_infpushO.v l.899-959 (TREP_IHDR_CELLS) at      's concrete Tr2/Sp/ZtRepP.trep *)
  Lemma rih_cells_of_trep : forall m t LA HA,
    ZtRepP.trep m t LA HA ->
    (zt_ihdr t <> 0 -> In (zt_ihdr t) (map fst (zt_ibufs t))) ->
    (forall b, In b (lib_arena LA) -> rblock_range (blk_addr b) (blk_size b)) ->
    rih_cells_r2 m t.
  Proof.
    intros m t LA HA TR IV RB.
    destruct TR as (IR & _ & HR & NDH & _ & _ & SY & VR & NDV).
    destruct IR as (h & e & n & c & emax & nmax & cmax & pad & IC & PL & CASE).
    exists h, e, n, c, emax, nmax, cmax, pad. split; [exact IC|].
    destruct (zt_ihdr t =? 0) eqn:IZ; [exact CASE|].
    assert (IZ' : zt_ihdr t <> 0) by (apply Z.eqb_neq; exact IZ).
    destruct CASE as (HIN & HAh & PE & PN & PC & EMX & NMX & CMX & LE & LN & LC).
    (* the header *)
    apply in_map_iff in HIN. destruct HIN as [[id' g] [Eid HINg]]. cbn [fst] in Eid.
    pose proof (proj1 (Forall_forall _ _) HR _ HINg) as HRg.
    assert (HLg : hd_lookup (zt_heads t) (zt_ihdr t) = g) by (rewrite <- Eid; apply rih_hd_lookup_in; assumption).
    rewrite Eid in HRg. destruct HRg as (IDP & (s & HAs & ILs & GC) & OE & ON & OC).
    rewrite HAh in HAs. injection HAs as <-.
    (* the view *)
    pose proof (IV IZ') as INV. apply in_map_iff in INV. destruct INV as [[id'' b] [Eid' INb]]. cbn [fst] in Eid'.
    assert (ILb : ib_lookup (zt_ibufs t) (zt_ihdr t) = b) by (rewrite <- Eid'; apply rih_ib_lookup_in; assumption).
    pose proof (SY id'' b INb) as SYb. cbv zeta in SYb. rewrite Eid', HLg in SYb. destruct SYb as (SE & SN & SC).
    pose proof (proj1 (Forall_forall _ _) VR _ INb) as VRb. unfold ZtRepP.view_rep in VRb. rewrite Eid', HLg in VRb.
    destruct VRb as (VE & VN & VC).
    assert (HV : ZtRepP.hview t (zt_ihdr t) = b).
    { unfold ZtRepP.hview. rewrite ILb, HLg. unfold ib_sync.
      destruct b as [be bn bc]; cbn [ib_extra ib_name ib_comm] in *.
      destruct (gzh_extra g) as [x|] eqn:GE; [rewrite (SE x eq_refl)|];
      (destruct (gzh_name g) as [y|] eqn:GN; [rewrite (SN y eq_refl)|]);
      (destruct (gzh_comment g) as [z|] eqn:GCm; [rewrite (SC z eq_refl)|]); reflexivity. }
    rewrite HV in PE, PN, PC, LE, LN, LC. rewrite HLg, ILb. rewrite HLg in EMX, NMX, CMX.
    (* the header struct: in the heap *)
    destruct GC as (S0 & S8 & S256 & ex & nm & cm & _ & _ & _ & GT & GTI & GX & GO & _ & GXL & _ & _ & _ & _ & _ & GH & GD
                    & RTI & RXL & _ & _ & _ & RT & RX & RO & RH & RD).
    destruct ILs as (blk & INblk & Eh & Szh). pose proof (RB blk (LibRepP.pay_arena_sub _ _ INblk)) as (R0 & R16 & Rn & RA & RI).
    change (Z.of_N SIZEOF_gz_header) with 80 in Szh.
    rewrite Z.add_0_r in GT.
    (* a buffer the driver sees: the header's own (head_rep) or the cleared one (view_rep) *)
    assert (BUF : forall (k : Z) (og ov : option (list Z)) (p cap : Z),
               (forall l, og = Some l -> ov = Some l) ->
               ZtRepP.obuf_cells m LA HA (ZtRepP.hkey (zt_ihdr t) k) og ->
               ZtRepP.obuf_cells m LA HA (ZtRepP.hkey (zt_ihdr t) k) (ZtRepP.cleared og ov) ->
               ZtRepP.obuf_ptr HA (ZtRepP.hkey (zt_ihdr t) k) ov p ->
               (forall l, ov = Some l -> Z.of_nat (length l) = cap) ->
               rih_buf_r2 m ov p cap).
    { intros k og ov p cap SYk OGk OVk PTk LNk. destruct ov as [l|]; [| exact PTk].
      assert (OB : ZtRepP.obuf_cells m LA HA (ZtRepP.hkey (zt_ihdr t) k) (Some l)).
      { destruct og as [l'|]; [| exact OVk]. rewrite (SYk l' eq_refl) in *. exact OGk. }
      eapply rih_buf_of_obuf; [exact OB| exact PTk| symmetry; apply LNk; reflexivity| exact RB]. }
    refine (conj _ (conj _ (conj _ (conj _ (conj GT (conj GTI (conj GX (conj GO (conj GXL (conj GH (conj GD
           (conj RT (conj RTI (conj RX (conj RO (conj RXL (conj RH (conj RD (conj _ (conj _ _)))))))))))))))))))).
    - Lia.lia.
    - exact S8.
    - Lia.lia.
    - Lia.lia.
    - eapply BUF; [exact SE| exact OE| exact VE| exact PE| exact LE].
    - eapply BUF; [exact SN| exact ON| exact VN| exact PN| exact LN].
    - eapply BUF; [exact SC| exact OC| exact VC| exact PC| exact LC].
  Qed.
End RihAtZtRepP.

Section LibRepRihProof.
  Context {rc : runConstT}.
  (** Tr2/LibRepP.v Section LibRepP's Variables and Hypotheses, word for word *)
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  Hypothesis trep_cells : forall m t LA HA, trep m t LA HA -> exists cs, cells_size cs = 48%nat /\ rw_cells psegs m (PDSL_STATICS + 40) cs.
  Hypothesis trep_begin : forall m t (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z),
      zt_ihdr t = 0 -> zt_heads t = [] -> zt_ibufs t = [] -> zt_win t = arr_make (Z.of_N SC_WIN) 0 ->
      rw_cells psegs m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      trep m t [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (fun _ => None).
  Hypothesis trep_t : forall m t t' LA HA, trep m t LA HA -> zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
      zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> trep m t' LA HA.
  (** 11-15 P_infpushO.v l.899-904 (TREP_IHDR_CELLS, rih_cells_of_trep's statement) over this Section's trep; at
      trep := Tr2/Sp/ZtRepP.trep it is [rih_cells_of_trep] above *)
  Hypothesis TREP_IHDR_CELLS : forall m t LA HA, trep m t LA HA ->
    (zt_ihdr t <> 0 -> In (zt_ihdr t) (map fst (zt_ibufs t))) ->
    (forall b, In b (lib_arena LA) -> rblock_range (blk_addr b) (blk_size b)) ->
    rih_cells_r2 m t.

  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).

  (** LR_RIH at librepP (11-15 P_infpushO.v l.2808-2814) *)
  Theorem LR_RIH_ok : LR_RIH_stmt LIB.
  Proof.
    intros stH LB m d ps LA LBL [HA LX] HP.
    pose proof (lux_ztinv srep_def srep_inf trep tfp m d ps LA LBL HA LX) as (_ & _ & _ & _ & ZIV & _).
    apply (TREP_IHDR_CELLS m (d_t d) LA HA (lux_trep LX) ZIV).
    intros b0 Hb0. apply (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP).
    apply in_or_app. right. apply in_or_app. left. apply In_lib_arena. exact Hb0.
  Qed.
End LibRepRihProof.
