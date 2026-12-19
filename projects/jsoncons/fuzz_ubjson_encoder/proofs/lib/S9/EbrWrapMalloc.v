(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require BvWfKernel.

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.jsoncons.fuzz_ubjson_encoder.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PropExec S8.CatExec S8.CatSim S8.SeqExec S8.StepTac S8.StoreOk S8.Hoare S8.WalkTac S8.ShapeAlg S8.SpinAlg S8.AsanAcct S8.HeapIface S8.HeapIfaceA S8.HeapIfaceAEx S8.As0StepLib.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import As0Tables.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.ArtMem S8.ArtTac S9.EbtInitCache S9.EbtPopulate1 S8.ArtRuns S8.ArtRunsMem S9.EbtCls S9.EbtFp S9.EbtClsRep S9.EbtClsGfa2 S9.EbtClsRefill S9.EbtCellEx S9.EbtByteCell S9.EbtCARSpec S9.EbtAlloc3Pure S9.EbtDepot S9.EbtUnwind S8.ArtBridge S9.EbtAllocate3 S9.EbrInv S9.EbtInvMallocPure S9.EbtInvMallocFp S9.EbrInvMalloc S9.EbtLift S9.EbtWrapPure S9.EbrWrapKit S9.EbtWrapMallocH S9.EbrWrapMallocA S9.EbrWrapMallocX S9.EbrWrapMallocC S9.EbrCredit S9.EbrCreditT.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import Eb0_code_r5fac4_60344.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.HeapIfaceAEx S8.ShadowRLawsB.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S9.EbrCredit S9.EbrCreditT S8.EarUkey.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Require OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib.L5FastLia. Require OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib.L5FastLiaT. Local Ltac lia := L5FastLiaT.plia1.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Abbreviation ASEGS := AsanUbsan.M.loaded_segments.
#[local] Abbreviation cellA := (cell AsanUbsan.M.loaded_segments).
#[local] Abbreviation wrA := (wr AsanUbsan.M.loaded_segments).
#[local] Notation "'U' r" := (bv_unsigned r) (at level 10, r at level 9).

Lemma art_fs_zone_out : forall rn (FPL : Z -> Prop) (x : word), art_run_ok rn ->
  (forall a, 0 <= a < 2 ^ 64 -> art_out (art_mrep_W rn) a -> ~ FPL a) ->
  (forall a, 0x10000 <= a < 0x69c000 -> ~ (0x217fc8 <= a < 0x667fe8) -> ~ FPL a) ->
  (forall a k, ar_fs (rn_ar rn) <= a -> a + k <= ar_fs (rn_ar rn) + FS_BYTES -> art_gap (art_mrep_W rn) a k) ->
  (forall lo len a, 0 <= lo -> 0 < len -> lo + len <= 2 ^ 47 -> apart lo len (rn_spb rn) (2 ^ 37 + 4096) ->
        HeapIfaceA.S lo <= a <= HeapIfaceA.S (lo + len - 1) -> art_gap (art_mrep_W rn) a 1) ->
  (forall a k, rn_t rn <= a -> a + k <= rn_t rn + 4096 -> (a + k <= rn_t rn + 208 \/ rn_t rn + 3160 <= a) -> art_gap (art_mrep_W rn) a k) ->
  (forall a k, rn_dtls rn <= a -> a + k <= rn_dtls rn + 4096 -> art_gap (art_mrep_W rn) a k) ->
  art_fs_zone rn (U x) -> ~ FPL (U x).
Proof.
  intros rn FPL x ROK NFPW NFPI GFS GSH GTH GDT Z. pose proof (u64_range x) as Rx. rok_open ROK. geo_open GEO.
  destruct Z as [Z|[Z|[Z|[(Z & NS)|[Z|Z]]]]].
  - apply NFPW; [exact Rx|]. apply (art_gap_out _ (U x) 1); [apply GFS; lia|lia].
  - apply NFPW; [exact Rx|]. apply (art_gap_out _ (U x) 1); [apply GTH; lia|lia].
  - apply NFPW; [exact Rx|]. apply (art_gap_out _ (U x) 1); [|lia].
    apply (GSH (ar_fs (rn_ar rn)) FS_BYTES (U x)); [lia|unfold FS_BYTES; lia|unfold FS_BYTES in *; lia|exact Afk|].
    pose proof (art_S_pred (ar_fs (rn_ar rn) + FS_BYTES)). lia.
  - apply NFPI; [exact Z|]. intros D. apply NS. unfold art_zone_statics. right; right; left. exact D.
  - apply NFPW; [exact Rx|]. apply (art_gap_out _ (U x) 1); [|lia].
    apply (GSH 0x10000 (0x69c000 - 0x10000) (U x)); [lia|lia|lia|unfold apart; lia|]. pose proof (art_S_pred 0x69c000). replace (0x10000 + (0x69c000 - 0x10000) - 1) with (0x69c000 - 1) by lia. lia.
  - apply NFPW; [exact Rx|]. apply (art_gap_out _ (U x) 1); [apply GDT; lia|lia].
Qed.

Lemma art_run_ok_v14 : forall rn, art_run_ok rn ->
  0x69c000 <= rn_l2 rn /\ 0x69c000 <= rn_blk rn /\ apart (ar_fs (rn_ar rn)) FS_BYTES (rn_kbase rn) 0x2000011000
  /\ 4096 <= rn_dtls rn /\ rn_dtls rn + 4096 <= rn_HI rn /\ (rn_dtls rn + 4096 <= 0x10000 \/ 0x69c000 <= rn_dtls rn) /\ app_mem (rn_dtls rn) 4096
  /\ apart (rn_dtls rn) 4096 (rn_t rn) 4096 /\ apart (rn_dtls rn) 4096 (rn_ctx rn) 4096 /\ apart (rn_dtls rn) 4096 (rn_kbase rn) 0x2000011000
  /\ apart (rn_dtls rn) 4096 (rn_parr rn) (2 ^ 23) /\ apart (rn_dtls rn) 4096 (rn_l2 rn) (2 ^ 20) /\ apart (rn_dtls rn) 4096 (rn_blk rn) (2 ^ 23)
  /\ apart (rn_dtls rn) 4096 (ar_fs (rn_ar rn)) FS_BYTES
  /\ apart (rn_t rn) 4096 (rn_kbase rn) 0x2000011000 /\ apart (rn_ctx rn) 4096 (rn_kbase rn) 0x2000011000
  /\ apart (rn_l2 rn) (2 ^ 20) (rn_kbase rn) 0x2000011000 /\ apart (rn_parr rn) (2 ^ 23) (rn_kbase rn) 0x2000011000
  /\ 0x10007fff8000 <= rn_kbase rn.
Proof. intros rn ROK. unfold art_run_ok in ROK. do 40 (destruct ROK as [_ ROK]). exact ROK. Qed.

Lemma art_mgap_dtls : forall rn a k, art_run_ok rn -> rn_dtls rn <= a -> a + k <= rn_dtls rn + 4096 -> art_gap (art_mrep_W rn) a k.
Proof.
  intros rn a k ROK Ha Hk. destruct (art_run_ok_v14 rn ROK) as (_ & _ & _ & D0 & D1 & D2 & D3 & D4 & _ & D6 & _ & D8 & D9 & _).
  rok_open ROK. geo_open GEO. destruct D3 as (_ & D3 & _). unfold BIGSHADOW_LO, BIGSHADOW_HI in D3.
  unfold art_mrep_W. cbn [art_gap fst snd]. unfold apart in *. clear - Ha Hk D0 D1 D2 D3 D4 D6 D8 D9 G1 G2 G4 G6 Eris Espb Kspb Kal. repeat split; try exact I; lia.
Qed.

Section Wrap.
Variable FSG : Type.
Variable FSINV : art_run -> FSG -> list fframe -> list fframe -> (word -> option byte) -> Prop.
Variables MAPS0 RESV0 NOACC0 : list (word * word).
Variables BASE BUDGET : Z.
Variable rn : art_run.
Variable scfg : SpuriousCfg.
Variable L : asan_layout.
Hypothesis Halloc : sc_alloc scfg = false.
Hypothesis Hwx : wx_segs_nowrap ASEGS.
Hypothesis STATIC : bridge_static ASEGS MAPS0 RESV0 NOACC0 (art_RES rn) (rn_HI rn) BUDGET LENMAX KMAX.
Hypothesis HLsegs : hl_segs L = ASEGS.
Hypothesis HLmalloc : hl_malloc L = 0x7a9c4.
Hypothesis HLscr : hl_scr_malloc L = 4096.
Hypothesis HLtp : hl_tp L = rn_tp rn.
Hypothesis HLlo : hl_img_lo L = 0x10000.
Hypothesis HLhi : hl_img_hi L = 0x69c000.
Hypothesis HLst : forall a, 0x217fc8 <= a < 0x667fe8 -> hl_rt_static L a.
Hypothesis HLk : 3 <= hl_k_per_malloc L.
Hypothesis HLlin : 0 <= hl_b_lin L.
Hypothesis HLov : 2 ^ 20 <= hl_b_overhead L.
Hypothesis FSLAW : art_fsinv_frame_law FSG FSINV.
Hypothesis FSKEYS : forall rn D g FF LK M, FSINV rn g FF LK M -> FSINV (art_rn_k rn D) g FF LK M.
Hypothesis FS_IN : forall gfs FF LK M, FSINV rn gfs FF LK M ->
  forall f, In f (FF ++ LK) -> ar_fs (rn_ar rn) <= ff_addr f /\ ff_addr f + ff_bytes (ff_class f) <= ar_fs (rn_ar rn) + FS_BYTES /\ 0 < ff_bytes (ff_class f).
Context {fx : PropExec.FPState}.
#[using="Halloc Hwx STATIC HLsegs HLscr HLtp HLlo HLhi HLst HLk HLlin HLov FSLAW FS_IN"] Theorem art_wrap_malloc_primary :
  forall (R : bvmap 5 word) (M : word -> option byte) (model : Model) (LB : list (Z * Z)) (FF LK : list fframe) (cr : credit) (A : list (Z * Z))
         (n rl rz qz rs qr qn m8 : Z) (K : ShapeAlg.TSet),
    art_ri_inv FSG MAPS0 RESV0 NOACC0 BASE BUDGET FSINV rn LB FF LK cr A M (vml_of model) -> m_halted model = None -> MInv A model ->
    getr R 10 = Z_to_bv 64 n -> 0 < n ->
    rl = AsanTab.rz_log n -> rz = 16 * 2 ^ rl -> rz = 16 * qz -> 1 <= qz <= 128 -> n = 8 * qn + m8 -> 0 <= m8 <= 7 -> rs = 8 * qr -> n <= rs <= n + 7 ->
    rs + rz <= 65536 ->
    acredit_ok L cr n -> getr R 4 = Z_to_bv 64 (hl_tp L) -> Hoare.ret_ok (getr R 1) ->
    astack_ok L (rn_ar rn) M (hl_scr_malloc L) (U (getr R 2)) ->
    K [] ->
    HeapIfaceAEr.HAR.amalloc_postG L (rn_ar rn) scfg (fun _ => art_iface FSG MAPS0 RESV0 NOACC0 BASE BUDGET FSINV rn) [] (adebit L cr n) fx R M model LB FF LK A n K ->
    srealizes ASEGS scfg (mkCfg (mkst R (0x7a9c4 : word) M (seg_rom ASEGS)) model) K.
Proof.
  intros R M model LB FF LK cr A n rl rz qz rs qr qn m8 K RI Hhalt HMI H10 Hn Erl Erz Erz16 Hqz En Hm8 Ers Hrs Hprim ACR H4 Hret AST HK0 POST.
  destruct RI as (G & REPr & FS & BV & CRED & CLI & KN & LZ & EG). cbn [vml_of fst snd] in REPr, BV, LZ, EG.
  pose proof (BINV_elim _ _ _ _ _ _ _ _ _ _ _ BV Hhalt HMI) as B0.
  pose proof REPr as (ROK & _ & _ & (_ & PRIM & _) & _). pose proof ROK as ROK'. rok_open ROK'. pose proof GEO as GEO'. geo_open GEO'.
  set (Sp := U (getr R 2)) in *. assert (H2 : getr R 2 = Z_to_bv 64 Sp) by (unfold Sp; symmetry; apply Z_to_bv_bv_unsigned).
  rewrite HLscr in AST. destruct AST as (S16 & SHI & SLE & STOP & SWR & SDEF).
  assert (HIeq : ahl_ceil (rn_ar rn) = rn_HI rn) by reflexivity. rewrite HIeq in SHI.
  pose proof CLI as (_ & _ & _ & _ & CS1 & CS2 & CS3 & CS4 & CS5 & CS6). rewrite HIeq in CS1, CS2.
  set (c := AsanTab.class_id (rs + rz)). pose proof (AsanTab.class_id_ok (rs + rz) ltac:(lia)) as (Hc & _). fold c in Hc.
  set (cl := g_cls FSG G c). destruct (PRIM c Hc) as (_ & OK & _ & (km & Emu) & _). fold cl in OK, Emu.
  destruct ACR as (AC1 & AC2).

  assert (CLSOK : forall c0, 1 <= c0 <= 30 -> art_cls_ok c0 (g_cls FSG G c0)) by (intros c0 Hc0; exact (proj1 (proj2 (PRIM c0 Hc0)))).
  destruct (art_cr_depot FSG BUDGET rn G LB cr CRED ltac:(lia)) as (kb & Edep).
  assert (EdepW : (kb <= g_depot FSG G)%nat) by (rewrite Edep; do 2 constructor).
  assert (Room : cl_cache cl = [] -> art_cls_needs_populate c cl = true -> cl_mu cl + 262144 <= 3758096384
                 /\ art_cls_mfa' cl (Z.of_nat (length (cl_free cl)) + art_cls_new c cl) <= 536870912).
  { intros _ NP. exact (art_cr_room FSG rn G LB _ REPr BUDGET cr CRED c Hc NP). }
  pose proof OK as (_ & (Hau0 & Haumu) & _).
  assert (EV : art_evok_list (art_EVOK (art_RES rn) BUDGET LENMAX KMAX) (g_log FSG G) (art_ca_events (rn_spb rn) c cl)).
  { apply (art_ca_evok (art_RES rn) BUDGET LENMAX KMAX (g_log FSG G) (rn_spb rn) (rn_qs rn) (rn_kbase rn) c cl km Hc OK Espb ltac:(lia) ltac:(lia)
             ltac:(left; reflexivity) Emu ltac:(lia) Room). exact (art_cr_budget_ca FSG BUDGET rn G LB cr CRED CLSOK). }
  assert (OKpre : art_cls_ok c (art_ca_pre c cl)) by (apply art_cls_ok_ca_pre; assumption).
  pose proof (art_live_of_binv MAPS0 RESV0 NOACC0 BASE BUDGET rn _ _ _ _ B0 KN) as LIVE.
  set (Mr0 := mrestrict (mkH (m_vm_lazy model) A) M) in *.
  assert (W0 : wrA Mr0 (Sp - 4096) 4096). { apply (art_stack_wr FSG rn G A (m_vm_lazy model) M Sp 4096 ROK LZ ltac:(lia) ltac:(lia) ltac:(lia)). rewrite <- HLsegs. exact SWR. }
  assert (RD0 : readable8 Mr0 Sp (ar_stack_top (rn_ar rn))). { apply (art_stack_readable FSG rn G A (m_vm_lazy model) M Sp (ar_stack_top (rn_ar rn)) ROK LZ ltac:(lia) ltac:(lia) SDEF). }
  assert (Hn1 : 1 <= n) by lia.
  set (raw0 := getr R 1) in *. set (w := art_ca_cptr c cl). set (ab := rn_spb rn + c * 2 ^ 32 + w * 16). set (u := ab + rz).
  assert (H4' : getr R 4 = Z_to_bv 64 (rn_tp rn)) by (rewrite <- HLtp; exact H4).
  set (Qm := fun (log' : list aev) (st : machine_state) =>
     exists regs' (Mr' : word -> option byte) b1, st = mkst regs' raw0 Mr' (seg_rom ASEGS) /\ log' = g_log FSG G ++ art_ca_events (rn_spb rn) c cl
       /\ getr regs' 10 = Z_to_bv 64 u /\ getr regs' 2 = Z_to_bv 64 Sp
       /\ (forall r : reg, In r [3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv -> getr regs' r = getr R r)
       /\ art_malloc_out rn Mr0 Mr' Sp n rz qz rs qr qn m8 km kb cl b1).
  apply (aruns_srealizes_h ASEGS scfg Halloc Hwx MAPS0 RESV0 NOACC0 (art_RES rn) (rn_HI rn) BASE BUDGET LENMAX KMAX STATIC Qm K model A M model (g_log FSG G))
    with (log := g_log FSG G) (s := restrict (bhid A model) (mkst R (0x7a9c4 : word) M (seg_rom ASEGS))) (A := A) (model := model);
    [ | exact HK0 | | reflexivity | exact B0 | apply bmodel_rt_refl | apply bhist_refl ].
  2: {
    rewrite restrict_mkst. change (mrestrict (bhid A model) M) with Mr0.
    eapply ar_steps; [apply art_malloc_thunk|].
    destruct (Z_lt_ge_dec n 8) as [Hsm|Hbg].
    - apply (art_wm_entry_small FSG _ _ Qm (g_log FSG G) R Mr0 (seg_rom ASEGS) raw0 rn G LB Sp n rl rz qz rs qr qn m8 km (ar_stack_top (rn_ar rn)) (ar_stack_bottom (rn_ar rn)) kb
               REPr eq_refl Hret H2 H4' H10 (conj Hn1 Hsm) Erl Erz Erz16 Hqz En Hm8 Ers Hrs Hprim ltac:(lia) ltac:(lia) S16 eq_refl eq_refl ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
               W0 RD0 Edep Emu Room EV).
      intros regs' Mr' b1 P10 P2 P1 PK OUT. exists regs', Mr', b1. split; [reflexivity|]. split; [reflexivity|]. split; [exact P10|]. split; [exact P2|]. split; [exact PK|exact OUT].
    - apply (art_wm_entry FSG _ _ Qm (g_log FSG G) R Mr0 (seg_rom ASEGS) raw0 rn G LB Sp n rl rz qz rs qr qn m8 km (ar_stack_top (rn_ar rn)) (ar_stack_bottom (rn_ar rn)) kb
               REPr eq_refl Hret H2 H4' H10 (proj1 (Z.ge_le_iff n 8) Hbg) Erl Erz Erz16 Hqz En Hm8 Ers Hrs Hprim ltac:(lia) ltac:(lia) S16 eq_refl eq_refl ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
               W0 RD0 Edep Emu Room EV).
      intros regs' Mr' b1 P10 P2 P1 PK OUT. exists regs', Mr', b1. split; [reflexivity|]. split; [reflexivity|]. split; [exact P10|]. split; [exact P2|]. split; [exact PK|exact OUT]. }

  intros log' A' ms' model' B1 RT BH (regs' & Mr' & b1 & Est & Elog & P10 & P2 & PK & OUT).
  destruct (restrict_eq_mkst _ _ _ _ _ _ Est) as (Ems & EMr). set (M1 := ms_mem ms') in *. rewrite Ems. subst Mr'.
  pose proof (art_mrep_new_shadow FSG rn G LB Mr0 (mrestrict (bhid A' model') M1) Sp n rz qz rs qr qn m8 km kb b1 REPr Hn1 Erz16 Hqz En Hm8 Ers (proj1 Hrs) Hprim ltac:(lia) Emu EdepW OUT LIVE OKpre) as NSH.
  destruct (art_mrep_bundle FSG rn G LB Mr0 (mrestrict (bhid A' model') M1) Sp n rz qz rs qr qn m8 km kb b1 REPr Hn1 Erz16 Hqz En Hm8 Ers (proj1 Hrs) Hprim ltac:(lia) Emu EdepW OUT LIVE OKpre)
    as (REP' & BA & FRL & NFPB & NFPW & NFPS & NFPI & GFS & GSH & GTH & NUM).
  fold c in REP', FRL, NFPB, NFPW, NFPS, NFPI, NUM. fold cl in REP', FRL, NFPB, NFPW, NFPS, NFPI, NUM. fold w in REP', FRL, NFPB, NFPW, NFPS, NFPI, NUM. fold ab in REP'. fold u in REP', BA.
  destruct NUM as (_ & Hfit & Hsz & Hw0 & Hwsz & Haumu' & Hmu3').
  set (FPL := art_malloc_fp_lin Sp (rn_t rn) (rn_spb rn) (rn_qs rn) c km w qz qr n (rn_l2 rn) (rn_blk rn)) in *.
  set (cl' := art_cls_pop (art_ca_pre c cl)).
  pose proof REP' as (_ & _ & _ & (_ & PRIM' & _) & CH' & _).
  destruct (PRIM' c Hc) as (RC' & _). cbn [art_gs_malloc g_cls] in RC'. rewrite Z.eqb_refl in RC'. fold cl' in RC'.
  destruct RC' as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wfa' & Wu')).
  pose proof OUT as (GRW & _ & _ & _ & _ & _ & CPw & _). fold c in CPw. fold cl in CPw. fold w in CPw.
  destruct (art_wmc_mem FSG rn G A A' M M1 model model' log' Sp n rz qz rs qr km cl' ROK Hc OK Emu Erz16 Ers Room eq_refl Elog BH GRW FRL Wu' Wfa') as (FRF & GRF & VIS).
  pose proof BH as (sfx & Esfx & INC & BH2 & _ & BH4 & BH5).
  assert (Esfx' : sfx = art_ca_events (rn_spb rn) c cl). { rewrite Elog in Esfx. apply app_inv_head in Esfx. symmetry. exact Esfx. }

  assert (LZ' : art_lazy_ok FSG rn (art_gs_malloc G (rn_spb rn) c w u n kb) A' (m_vm_lazy model')).
  { apply (art_wmx_lazy FSG rn G A (m_vm_lazy model) A' (m_vm_lazy model') c w u n kb LZ INC).
    - intros x Hx. exact (proj1 (BH2 x Hx)).
    - intros wd Hwd. destruct (BH4 wd Hwd) as [Hin|(len & r & Hev & _)]; [exact Hin|]. exfalso. rewrite Esfx' in Hev. exact (art_ca_events_no_null _ _ _ _ _ Hev).
    - intros x Hx. destruct (BH5 x Hx) as [Hl|(a & l & Hev & _)]; [exact Hl|]. exfalso. rewrite Esfx' in Hev. exact (art_ca_events_no_nr _ _ _ _ _ Hev).
    - intros x. cbv zeta. exact (VIS x). }

  specialize (CH' c Hc). cbv zeta in CH'. destruct CH' as (_ & _ & _ & III').
  assert (CPw' : art_cptr_ok (AsanTab.class_size c) (cl_au (g_cls FSG (art_gs_malloc G (rn_spb rn) c w u n kb) c)) w).
  { cbn [art_gs_malloc g_cls]. rewrite Z.eqb_refl. exact CPw. }
  specialize (III' w CPw'). cbn [art_gs_malloc g_st] in III'. rewrite !Z.eqb_refl in III'. cbn [andb] in III'. destruct NSH as (SHz & SHp).
  assert (SHu : shadow_blk M1 u n).
  { split; [intros j Hj; exact (art_byte_unrestrict _ _ _ _ (SHz j Hj))|intros Hm; exact (art_byte_unrestrict _ _ _ _ (SHp Hm))]. }
  assert (Hu1 : rn_spb rn + 2 ^ 32 + 16 <= u) by (unfold u, ab; lia).
  assert (Hu2 : u + n <= rn_spb rn + 2 ^ 37) by (unfold u, ab; lia).
  assert (DEFu : defined M1 u n).
  { intros i Hi. pose proof (art_wr_wview ASEGS (mrestrict (bhid A' model') M1) (rn_spb rn + c * 2 ^ 32) (cl_mu cl') ltac:(clear - G4 Hc; lia) ltac:(unfold cl'; cbn [art_cls_pop cl_mu]; clear - G2 G6 Eris Hmu3' Hc; lia) Wu' (Z_to_bv 64 (u + i))) as V.
    rewrite art_u_lit in V by (unfold u, ab; clear - Hi G1 G2 G4 G6 Eris Hc Hw0 Hwsz Haumu' Hmu3' Hfit Hsz Hrs Hqz Erz16 Hn1; lia). specialize (V ltac:(unfold cl'; cbn [art_cls_pop cl_mu]; unfold u, ab; clear - Hi G1 G2 G4 G6 Eris Hc Hw0 Hwsz Haumu' Hmu3' Hfit Hsz Hrs Hqz Erz16 Hn1; lia)).
    rewrite art_wview_off in V by (rewrite art_u_lit by (unfold u, ab; clear - Hi G1 G2 G4 G6 Eris Hc Hw0 Hwsz Haumu' Hmu3' Hfit Hsz Hrs Hqz Erz16 Hn1; lia); right; unfold u, ab; clear - Hi G1 G2 G4 G6 Eris Hc Hw0 Hwsz Haumu' Hmu3' Hfit Hsz Hrs Hqz Erz16 Hn1; lia). unfold mrestrict in V. destruct (bhid A' model' (Z_to_bv 64 (u + i))); [exfalso; apply V; reflexivity|exact V]. }
  assert (Hu16 : u mod 16 = 0). { unfold u, ab. rewrite Espb, Erz16. replace (65536 * rn_qs rn + c * 2 ^ 32 + w * 16 + 16 * qz) with ((4096 * rn_qs rn + c * 2 ^ 28 + w + qz) * 16) by lia. apply Z_mod_mult. }
  assert (SCR : forall a, Sp - 4096 <= a < Sp -> M (Z_to_bv 64 a) <> None).
  { intros a Ha. assert (WM : wrA M (Sp - 4096) 4096) by (intros d k Hd Hk; rewrite <- HLsegs; apply SWR; assumption).
    pose proof (art_wr_wview ASEGS M (Sp - 4096) 4096 ltac:(clear - SHI G1; lia) ltac:(clear - SLE STOP; lia) WM (Z_to_bv 64 a)) as V. rewrite art_u_lit in V by (clear - Ha SHI G1 SLE STOP; lia). specialize (V ltac:(clear - Ha; lia)).
    rewrite art_wview_off in V by (rewrite art_u_lit by (clear - Ha SHI G1 SLE STOP; lia); right; clear - Ha SHI G1; lia). exact V. }
  assert (EG' : art_eager_ok ((u, n) :: LB) A' (m_vm_lazy model')).
  { apply (art_wmx_eager FSG rn (art_gs_malloc G (rn_spb rn) c w u n kb) LB A (m_vm_lazy model) A' (m_vm_lazy model') u n EG (bi_awf _ _ _ _ _ _ _ _ _ _ _ B1) LZ').
    - intros x Hx. destruct (BH5 x Hx) as [Hl|(a & l & Hev & _)]; [exact Hl|]. exfalso. rewrite Esfx' in Hev. exact (art_ca_events_no_nr _ _ _ _ _ Hev).
    - exact G4.
    - exact Abk.
    - lia.
    - exact Hu2.
    - assert (CMu : forall a, u <= a < u + n -> rn_spb rn + c * 2 ^ 32 <= a < rn_spb rn + c * 2 ^ 32 + cl_mu cl').
      { intros a Ha. unfold cl'. cbn [art_cls_pop cl_mu]. unfold u, ab in Ha. clear - Ha Hrs Hfit Hw0 Hwsz Haumu' Erz16 Hqz. lia. }
      intros a Ha. right; left. exists c. split; [exact Hc|]. left. cbn [art_gs_malloc g_cls]. rewrite Z.eqb_refl. exact (CMu a Ha). }
  destruct LZ' as (LZ1 & LZ2 & LZ3 & LZ4).
  destruct (art_wmc_client L HLlo HLhi HLst rn LB FF LK A A' M M1 FPL Sp u n ROK CLI INC GRF FRF BA NFPB NFPW NFPS NFPI GFS GSH (FS_IN _ _ _ _ FS) SCR Hu1 Hu2 Hu16 Hn DEFu SHu LZ3)
    as (CLI' & ABR & FFA & AHP).

  assert (RI' : art_ri_inv FSG MAPS0 RESV0 NOACC0 BASE BUDGET FSINV rn ((u, n) :: LB) FF LK (adebit L cr n) A' M1 (vml_of model')).
  { exists (art_gs_malloc G (rn_spb rn) c w u n kb). cbn [vml_of fst snd].
    split; [exact REP'|]. split.
    { cbn [art_gs_malloc g_fs]. apply (FSLAW rn (g_fs FSG G) FF LK M M1 FS GRF). intros x Hz. apply FRF.
      exact (art_fs_zone_out rn FPL x ROK NFPW NFPI GFS GSH GTH (fun a k => art_mgap_dtls rn a k ROK) Hz). }
    split. { cbn [art_gs_malloc g_log]. pose proof B1 as B1'. rewrite Elog in B1'. exact (BINV_intro _ _ _ _ _ _ _ _ _ _ _ B1'). }
    split. { unfold adebit. apply (art_wmx_creditR FSG BUDGET rn G LB cr CRED CLSOK c w u n kb _ _ Hc Edep); [lia|].
             assert (0 <= hl_b_lin L * n) by (apply Z.mul_nonneg_nonneg; lia). lia. }
    split; [exact CLI'|]. split; [exact KN|]. split; [repeat split; assumption|exact EG']. }
  cbv beta zeta delta [HeapIfaceAEr.HAR.amalloc_postG] in POST. rewrite <- HLsegs.
  apply (POST regs' M1 model' A' u ltac:(unfold HeapIfaceAEr.HAR.ngrant; clear - Hn Hrs Hprim Erz16 Hqz; lia) P10).
  - apply art_kept_preserved; [rewrite P2, H2; reflexivity|exact PK].
  - exact ABR.
  - exact BA.
  - exact FFA.
  - exact DEFu.
  - exact SHu.
  - rewrite HLscr. exact AHP.
  - exact RT.
  - exact INC.
  - exact (bi_minv _ _ _ _ _ _ _ _ _ _ _ B1).
  - exact RI'.
Qed.

#[using="Halloc Hwx STATIC HLsegs HLscr HLtp HLlo HLhi HLst HLk HLlin HLov FSLAW FS_IN FSKEYS"] Theorem art_wrap_malloc_primaryU :
  forall (R : bvmap 5 word) (M : word -> option byte) (model : Model) (LB : list (Z * Z)) (FF LK : list fframe) (cr : credit) (A : list (Z * Z))
         (n rl rz qz rs qr qn m8 : Z) (K : ShapeAlg.TSet) (Kz : list Z) (warm : bool),
    art_ri_inv FSG MAPS0 RESV0 NOACC0 BASE BUDGET FSINV rn LB FF LK cr A M (vml_of model) -> m_halted model = None -> MInv A model ->
    getr R 10 = Z_to_bv 64 n -> 0 < n ->
    rl = AsanTab.rz_log n -> rz = 16 * 2 ^ rl -> rz = 16 * qz -> 1 <= qz <= 128 -> n = 8 * qn + m8 -> 0 <= m8 <= 7 -> rs = 8 * qr -> n <= rs <= n + 7 ->
    rs + rz <= 65536 ->
    (if warm then In Kz (rn_keys rn) /\ 64 <= n <= 128 /\ 1 <= fst cr else acredit_ok L cr n) ->
    getr R 4 = Z_to_bv 64 (hl_tp L) -> Hoare.ret_ok (getr R 1) ->
    astack_ok L (rn_ar rn) M (hl_scr_malloc L) (U (getr R 2)) ->
    ukeyG L (rn_ar rn) 0x7ac68 (mrestrict (mkH (m_vm_lazy model) A) M) (U (getr R 2)) (U (getr R 1)) (U (getr R 8)) Kz ->
    K [] ->
    HeapIfaceAEr.HAR.amalloc_postG L (rn_ar rn) scfg (fun D => art_iface FSG MAPS0 RESV0 NOACC0 BASE BUDGET FSINV (art_rn_k rn D)) (Kz :: rn_keys rn)
         (if warm then (fst cr - 1, snd cr) else adebit L cr n) fx R M model LB FF LK A n K ->
    srealizes ASEGS scfg (mkCfg (mkst R (0x7a9c4 : word) M (seg_rom ASEGS)) model) K.
Proof.
  intros R M model LB FF LK cr A n rl rz qz rs qr qn m8 K Kz warm RI Hhalt HMI H10 Hn Erl Erz Erz16 Hqz En Hm8 Ers Hrs Hprim ACR H4 Hret AST UKz HKnil POST.
  destruct RI as (G & REPr & FS & BV & CRED & CLI & KN & LZ & EG). cbn [vml_of fst snd] in REPr, BV, LZ, EG.
  pose proof (BINV_elim _ _ _ _ _ _ _ _ _ _ _ BV Hhalt HMI) as B0.
  pose proof REPr as (ROK & _ & _ & (_ & PRIM & _) & _). pose proof ROK as ROK'. rok_open ROK'. pose proof GEO as GEO'. geo_open GEO'.
  set (Sp := U (getr R 2)) in *. assert (H2 : getr R 2 = Z_to_bv 64 Sp) by (unfold Sp; symmetry; apply Z_to_bv_bv_unsigned).
  rewrite HLscr in AST. destruct AST as (S16 & SHI & SLE & STOP & SWR & SDEF).
  assert (HIeq : ahl_ceil (rn_ar rn) = rn_HI rn) by reflexivity. rewrite HIeq in SHI.
  pose proof CLI as (_ & _ & _ & _ & CS1 & CS2 & CS3 & CS4 & CS5 & CS6). rewrite HIeq in CS1, CS2.
  set (c := AsanTab.class_id (rs + rz)). pose proof (AsanTab.class_id_ok (rs + rz) ltac:(lia)) as (Hc & _). fold c in Hc.
  set (cl := g_cls FSG G c). destruct (PRIM c Hc) as (_ & OK & _ & (km & Emu) & _). fold cl in OK, Emu.
  assert (HK0 : 1 <= fst cr) by (clear - ACR HLk; destruct warm; [exact (proj2 (proj2 ACR)) | destruct ACR as (AC1 & AC2); lia]).

  assert (CLSOK : forall c0, 1 <= c0 <= 30 -> art_cls_ok c0 (g_cls FSG G c0)) by (intros c0 Hc0; exact (proj1 (proj2 (PRIM c0 Hc0)))).
  destruct (art_cr_kbU FSG G warm Kz (rn_keys rn) (art_cr_depot FSG BUDGET rn G LB cr CRED HK0) ltac:(intros Ew; rewrite Ew in ACR; exact (proj1 ACR))) as (kb0 & kb & Edep0 & EdepW & HKB & KBW).
  assert (HK1 : In Kz (rn_keys rn) \/ (1 <= Datatypes.S kb0)%nat) by (right; clear; Lia.lia).
  assert (Room : cl_cache cl = [] -> art_cls_needs_populate c cl = true -> cl_mu cl + 262144 <= 3758096384
                 /\ art_cls_mfa' cl (Z.of_nat (length (cl_free cl)) + art_cls_new c cl) <= 536870912).
  { intros _ NP. exact (art_cr_room FSG rn G LB _ REPr BUDGET cr CRED c Hc NP). }
  pose proof OK as (_ & (Hau0 & Haumu) & _).
  assert (EV : art_evok_list (art_EVOK (art_RES rn) BUDGET LENMAX KMAX) (g_log FSG G) (art_ca_events (rn_spb rn) c cl)).
  { apply (art_ca_evok (art_RES rn) BUDGET LENMAX KMAX (g_log FSG G) (rn_spb rn) (rn_qs rn) (rn_kbase rn) c cl km Hc OK Espb ltac:(lia) ltac:(lia)
             ltac:(left; reflexivity) Emu ltac:(lia) Room). exact (art_cr_budget_ca FSG BUDGET rn G LB cr CRED CLSOK). }
  assert (OKpre : art_cls_ok c (art_ca_pre c cl)) by (apply art_cls_ok_ca_pre; assumption).
  pose proof (art_live_of_binv MAPS0 RESV0 NOACC0 BASE BUDGET rn _ _ _ _ B0 KN) as LIVE.
  set (Mr0 := mrestrict (mkH (m_vm_lazy model) A) M) in *.
  assert (W0 : wrA Mr0 (Sp - 4096) 4096). { apply (art_stack_wr FSG rn G A (m_vm_lazy model) M Sp 4096 ROK LZ ltac:(lia) ltac:(lia) ltac:(lia)). rewrite <- HLsegs. exact SWR. }
  assert (RD0 : readable8 Mr0 Sp (ar_stack_top (rn_ar rn))). { apply (art_stack_readable FSG rn G A (m_vm_lazy model) M Sp (ar_stack_top (rn_ar rn)) ROK LZ ltac:(lia) ltac:(lia) SDEF). }
  assert (Hn1 : 1 <= n) by lia.
  set (raw0 := getr R 1) in *. set (w := art_ca_cptr c cl). set (ab := rn_spb rn + c * 2 ^ 32 + w * 16). set (u := ab + rz).
  assert (H4' : getr R 4 = Z_to_bv 64 (rn_tp rn)) by (rewrite <- HLtp; exact H4).
  set (Qm := fun (log' : list aev) (st : machine_state) =>
     exists regs' (Mr' : word -> option byte) b1, st = mkst regs' raw0 Mr' (seg_rom ASEGS) /\ log' = g_log FSG G ++ art_ca_events (rn_spb rn) c cl
       /\ getr regs' 10 = Z_to_bv 64 u /\ getr regs' 2 = Z_to_bv 64 Sp
       /\ (forall r : reg, In r [3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv -> getr regs' r = getr R r)
       /\ art_malloc_out rn Mr0 Mr' Sp n rz qz rs qr qn m8 km kb cl b1
       /\ DInvK (rn_l2 rn) (rn_blk rn) kb (Kz :: rn_keys rn) Mr').
  apply (aruns_srealizes_h ASEGS scfg Halloc Hwx MAPS0 RESV0 NOACC0 (art_RES rn) (rn_HI rn) BASE BUDGET LENMAX KMAX STATIC Qm K model A M model (g_log FSG G))
    with (log := g_log FSG G) (s := restrict (bhid A model) (mkst R (0x7a9c4 : word) M (seg_rom ASEGS))) (A := A) (model := model);
    [ | exact HKnil | | reflexivity | exact B0 | apply bmodel_rt_refl | apply bhist_refl ].
  2: {
    rewrite restrict_mkst. change (mrestrict (bhid A model) M) with Mr0.
    eapply ar_steps; [apply art_malloc_thunk|].
    destruct (Z_lt_ge_dec n 8) as [Hsm|Hbg].
    - apply (art_wm_entry_smallU FSG _ _ Qm (g_log FSG G) R Mr0 (seg_rom ASEGS) raw0 rn G LB Sp n rl rz qz rs qr qn m8 km (ar_stack_top (rn_ar rn)) (ar_stack_bottom (rn_ar rn)) kb L Kz (Datatypes.S kb0)
               REPr eq_refl Hret H2 H4' H10 (conj Hn1 Hsm) Erl Erz Erz16 Hqz En Hm8 Ers Hrs Hprim ltac:(lia) ltac:(lia) S16 eq_refl eq_refl ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
               W0 HLsegs UKz Edep0 HK1 HKB Emu Room EV).
      intros regs' Mr' b1 P10 P2 P1 PK OUT DIz. exists regs', Mr', b1. split; [reflexivity|]. split; [reflexivity|]. split; [exact P10|]. split; [exact P2|]. split; [exact PK|]. split; [exact OUT|exact DIz].
    - apply (art_wm_entryU FSG _ _ Qm (g_log FSG G) R Mr0 (seg_rom ASEGS) raw0 rn G LB Sp n rl rz qz rs qr qn m8 km (ar_stack_top (rn_ar rn)) (ar_stack_bottom (rn_ar rn)) kb L Kz (Datatypes.S kb0)
               REPr eq_refl Hret H2 H4' H10 (proj1 (Z.ge_le_iff n 8) Hbg) Erl Erz Erz16 Hqz En Hm8 Ers Hrs Hprim ltac:(lia) ltac:(lia) S16 eq_refl eq_refl ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
               W0 HLsegs UKz Edep0 HK1 HKB Emu Room EV).
      intros regs' Mr' b1 P10 P2 P1 PK OUT DIz. exists regs', Mr', b1. split; [reflexivity|]. split; [reflexivity|]. split; [exact P10|]. split; [exact P2|]. split; [exact PK|]. split; [exact OUT|exact DIz]. }

  intros log' A' ms' model' B1 RT BH (regs' & Mr' & b1 & Est & Elog & P10 & P2 & PK & OUT & DIz).
  destruct (restrict_eq_mkst _ _ _ _ _ _ Est) as (Ems & EMr). set (M1 := ms_mem ms') in *. rewrite Ems. subst Mr'.
  pose proof (art_mrep_new_shadow FSG rn G LB Mr0 (mrestrict (bhid A' model') M1) Sp n rz qz rs qr qn m8 km kb b1 REPr Hn1 Erz16 Hqz En Hm8 Ers (proj1 Hrs) Hprim ltac:(lia) Emu EdepW OUT LIVE OKpre) as NSH.
  destruct (art_mrep_bundle FSG rn G LB Mr0 (mrestrict (bhid A' model') M1) Sp n rz qz rs qr qn m8 km kb b1 REPr Hn1 Erz16 Hqz En Hm8 Ers (proj1 Hrs) Hprim ltac:(lia) Emu EdepW OUT LIVE OKpre)
    as (REP' & BA & FRL & NFPB & NFPW & NFPS & NFPI & GFS & GSH & GTH & NUM).
  fold c in REP', FRL, NFPB, NFPW, NFPS, NFPI, NUM. fold cl in REP', FRL, NFPB, NFPW, NFPS, NFPI, NUM. fold w in REP', FRL, NFPB, NFPW, NFPS, NFPI, NUM. fold ab in REP'. fold u in REP', BA.
  destruct NUM as (_ & Hfit & Hsz & Hw0 & Hwsz & Haumu' & Hmu3').
  set (FPL := art_malloc_fp_lin Sp (rn_t rn) (rn_spb rn) (rn_qs rn) c km w qz qr n (rn_l2 rn) (rn_blk rn)) in *.
  set (cl' := art_cls_pop (art_ca_pre c cl)).
  pose proof REP' as (_ & _ & _ & (_ & PRIM' & _) & CH' & _).
  destruct (PRIM' c Hc) as (RC' & _). cbn [art_gs_malloc g_cls] in RC'. rewrite Z.eqb_refl in RC'. fold cl' in RC'.
  destruct RC' as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wfa' & Wu')).
  pose proof OUT as (GRW & _ & _ & _ & _ & _ & CPw & _). fold c in CPw. fold cl in CPw. fold w in CPw.
  destruct (art_wmc_mem FSG rn G A A' M M1 model model' log' Sp n rz qz rs qr km cl' ROK Hc OK Emu Erz16 Ers Room eq_refl Elog BH GRW FRL Wu' Wfa') as (FRF & GRF & VIS).
  pose proof BH as (sfx & Esfx & INC & BH2 & _ & BH4 & BH5).
  assert (Esfx' : sfx = art_ca_events (rn_spb rn) c cl). { rewrite Elog in Esfx. apply app_inv_head in Esfx. symmetry. exact Esfx. }

  assert (LZ' : art_lazy_ok FSG rn (art_gs_malloc G (rn_spb rn) c w u n kb) A' (m_vm_lazy model')).
  { apply (art_wmx_lazy FSG rn G A (m_vm_lazy model) A' (m_vm_lazy model') c w u n kb LZ INC).
    - intros x Hx. exact (proj1 (BH2 x Hx)).
    - intros wd Hwd. destruct (BH4 wd Hwd) as [Hin|(len & r & Hev & _)]; [exact Hin|]. exfalso. rewrite Esfx' in Hev. exact (art_ca_events_no_null _ _ _ _ _ Hev).
    - intros x Hx. destruct (BH5 x Hx) as [Hl|(a & l & Hev & _)]; [exact Hl|]. exfalso. rewrite Esfx' in Hev. exact (art_ca_events_no_nr _ _ _ _ _ Hev).
    - intros x. cbv zeta. exact (VIS x). }

  specialize (CH' c Hc). cbv zeta in CH'. destruct CH' as (_ & _ & _ & III').
  assert (CPw' : art_cptr_ok (AsanTab.class_size c) (cl_au (g_cls FSG (art_gs_malloc G (rn_spb rn) c w u n kb) c)) w).
  { cbn [art_gs_malloc g_cls]. rewrite Z.eqb_refl. exact CPw. }
  specialize (III' w CPw'). cbn [art_gs_malloc g_st] in III'. rewrite !Z.eqb_refl in III'. cbn [andb] in III'. destruct NSH as (SHz & SHp).
  assert (SHu : shadow_blk M1 u n).
  { split; [intros j Hj; exact (art_byte_unrestrict _ _ _ _ (SHz j Hj))|intros Hm; exact (art_byte_unrestrict _ _ _ _ (SHp Hm))]. }
  assert (Hu1 : rn_spb rn + 2 ^ 32 + 16 <= u) by (unfold u, ab; lia).
  assert (Hu2 : u + n <= rn_spb rn + 2 ^ 37) by (unfold u, ab; lia).
  assert (DEFu : defined M1 u n).
  { intros i Hi. pose proof (art_wr_wview ASEGS (mrestrict (bhid A' model') M1) (rn_spb rn + c * 2 ^ 32) (cl_mu cl') ltac:(clear - G4 Hc; lia) ltac:(unfold cl'; cbn [art_cls_pop cl_mu]; clear - G2 G6 Eris Hmu3' Hc; lia) Wu' (Z_to_bv 64 (u + i))) as V.
    rewrite art_u_lit in V by (unfold u, ab; clear - Hi G1 G2 G4 G6 Eris Hc Hw0 Hwsz Haumu' Hmu3' Hfit Hsz Hrs Hqz Erz16 Hn1; lia). specialize (V ltac:(unfold cl'; cbn [art_cls_pop cl_mu]; unfold u, ab; clear - Hi G1 G2 G4 G6 Eris Hc Hw0 Hwsz Haumu' Hmu3' Hfit Hsz Hrs Hqz Erz16 Hn1; lia)).
    rewrite art_wview_off in V by (rewrite art_u_lit by (unfold u, ab; clear - Hi G1 G2 G4 G6 Eris Hc Hw0 Hwsz Haumu' Hmu3' Hfit Hsz Hrs Hqz Erz16 Hn1; lia); right; unfold u, ab; clear - Hi G1 G2 G4 G6 Eris Hc Hw0 Hwsz Haumu' Hmu3' Hfit Hsz Hrs Hqz Erz16 Hn1; lia). unfold mrestrict in V. destruct (bhid A' model' (Z_to_bv 64 (u + i))); [exfalso; apply V; reflexivity|exact V]. }
  assert (Hu16 : u mod 16 = 0). { unfold u, ab. rewrite Espb, Erz16. replace (65536 * rn_qs rn + c * 2 ^ 32 + w * 16 + 16 * qz) with ((4096 * rn_qs rn + c * 2 ^ 28 + w + qz) * 16) by lia. apply Z_mod_mult. }
  assert (SCR : forall a, Sp - 4096 <= a < Sp -> M (Z_to_bv 64 a) <> None).
  { intros a Ha. assert (WM : wrA M (Sp - 4096) 4096) by (intros d k Hd Hk; rewrite <- HLsegs; apply SWR; assumption).
    pose proof (art_wr_wview ASEGS M (Sp - 4096) 4096 ltac:(clear - SHI G1; lia) ltac:(clear - SLE STOP; lia) WM (Z_to_bv 64 a)) as V. rewrite art_u_lit in V by (clear - Ha SHI G1 SLE STOP; lia). specialize (V ltac:(clear - Ha; lia)).
    rewrite art_wview_off in V by (rewrite art_u_lit by (clear - Ha SHI G1 SLE STOP; lia); right; clear - Ha SHI G1; lia). exact V. }
  assert (EG' : art_eager_ok ((u, n) :: LB) A' (m_vm_lazy model')).
  { apply (art_wmx_eager FSG rn (art_gs_malloc G (rn_spb rn) c w u n kb) LB A (m_vm_lazy model) A' (m_vm_lazy model') u n EG (bi_awf _ _ _ _ _ _ _ _ _ _ _ B1) LZ').
    - intros x Hx. destruct (BH5 x Hx) as [Hl|(a & l & Hev & _)]; [exact Hl|]. exfalso. rewrite Esfx' in Hev. exact (art_ca_events_no_nr _ _ _ _ _ Hev).
    - exact G4.
    - exact Abk.
    - lia.
    - exact Hu2.
    - assert (CMu : forall a, u <= a < u + n -> rn_spb rn + c * 2 ^ 32 <= a < rn_spb rn + c * 2 ^ 32 + cl_mu cl').
      { intros a Ha. unfold cl'. cbn [art_cls_pop cl_mu]. unfold u, ab in Ha. clear - Ha Hrs Hfit Hw0 Hwsz Haumu' Erz16 Hqz. lia. }
      intros a Ha. right; left. exists c. split; [exact Hc|]. left. cbn [art_gs_malloc g_cls]. rewrite Z.eqb_refl. exact (CMu a Ha). }
  destruct LZ' as (LZ1 & LZ2 & LZ3 & LZ4).
  destruct (art_wmc_client L HLlo HLhi HLst rn LB FF LK A A' M M1 FPL Sp u n ROK CLI INC GRF FRF BA NFPB NFPW NFPS NFPI GFS GSH (FS_IN _ _ _ _ FS) SCR Hu1 Hu2 Hu16 Hn DEFu SHu LZ3)
    as (CLI' & ABR & FFA & AHP).

  assert (HREG : warm = true -> art_irr (rn_spb rn) (u - 16, n) = false).
  { intros Ew. rewrite Ew in ACR. destruct ACR as (_ & HnW & _).
    assert (Hrz : rs + rz <= 192 /\ 32 <= rz).
    { rewrite Erz, Erl. unfold AsanTab.rz_log. clear - HnW Hrs Ers.
      destruct (Z.leb_spec n 48); [exfalso; lia|]. destruct (Z.leb_spec n 96); [change (2 ^ 1) with 2; lia|].
      destruct (Z.leb_spec n 448); [change (2 ^ 2) with 4; lia|exfalso; lia]. }
    assert (Hc7 : c < 7).
    { unfold c, AsanTab.class_id. replace (rs + rz <=? 512) with true by (symmetry; apply Z.leb_le; clear - Hrz; lia). cbv iota.
      apply Z.div_lt_upper_bound; [clear; lia|clear - Hrz; lia]. }
    unfold art_irr. cbn [fst snd]. unfold u, ab. rewrite !Bool.orb_false_iff. clear - HnW Hrz Hc7 Hc Hfit Hsz Hw0 Hwsz Haumu' Hmu3' Hqz Erz16.
    split; [split|]; [apply Z.ltb_ge; lia | apply Z.ltb_ge; lia | apply Z.leb_gt; lia]. }

  assert (RI' : art_ri_inv FSG MAPS0 RESV0 NOACC0 BASE BUDGET FSINV rn ((u, n) :: LB) FF LK (if warm then (fst cr - 1, snd cr) else adebit L cr n) A' M1 (vml_of model')).
  { exists (art_gs_malloc G (rn_spb rn) c w u n kb). cbn [vml_of fst snd].
    split; [exact REP'|]. split.
    { cbn [art_gs_malloc g_fs]. apply (FSLAW rn (g_fs FSG G) FF LK M M1 FS GRF). intros x Hz. apply FRF.
      exact (art_fs_zone_out rn FPL x ROK NFPW NFPI GFS GSH GTH (fun a k => art_mgap_dtls rn a k ROK) Hz). }
    split. { cbn [art_gs_malloc g_log]. pose proof B1 as B1'. rewrite Elog in B1'. exact (BINV_intro _ _ _ _ _ _ _ _ _ _ _ B1'). }
    split. { exact (art_wmx_creditU FSG BUDGET rn G LB cr CRED CLSOK warm L (In Kz (rn_keys rn)) c w u n kb Hc HLk ltac:(apply Z.mul_nonneg_nonneg; clear - HLlin Hn; lia)
                      ltac:(clear - HLov; lia) ACR KBW HREG). }
    split; [exact CLI'|]. split; [exact KN|]. split; [repeat split; assumption|exact EG']. }
  cbv beta zeta delta [HeapIfaceAEr.HAR.amalloc_postG] in POST. rewrite <- HLsegs.
  apply (POST regs' M1 model' A' u ltac:(unfold HeapIfaceAEr.HAR.ngrant; clear - Hn Hrs Hprim Erz16 Hqz; lia) P10).
  - apply art_kept_preserved; [rewrite P2, H2; reflexivity|exact PK].
  - exact ABR.
  - exact BA.
  - exact FFA.
  - exact DEFu.
  - exact SHu.
  - rewrite HLscr. exact AHP.
  - exact RT.
  - exact INC.
  - exact (bi_minv _ _ _ _ _ _ _ _ _ _ _ B1).
  - apply (art_ri_inv_keys FSG MAPS0 RESV0 NOACC0 BASE BUDGET FSINV FSKEYS rn (Kz :: rn_keys rn) _ _ _ _ _ _ _ RI').
    intros k1 H1. exact (art_dk_up _ _ _ _ _ _ _ H1 DIz).
Qed.
End Wrap.
