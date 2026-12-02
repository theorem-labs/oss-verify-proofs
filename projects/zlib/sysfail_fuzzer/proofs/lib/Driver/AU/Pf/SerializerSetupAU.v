(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem RunConst Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import ABase AImg AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMallocTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU ShadowA DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerGzipEntryAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA ShadowWrA StackA LayoutA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vnvA A_serfrSAU A_serKeptA LibRepA NoteKitA ShadowKitA ShzArithA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA RtCellsHeapA GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwbodyFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Frame Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_ser_callS.
Import ListNotations.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (AsanCtrl.aptr * Z * Z)%type.
Local Open Scope Z_scope.
#[local] Abbreviation Saddr F := (ac_sp F + SAU_S_OFF).
#[local] Abbreviation Wret F := (A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F) ++ [(Saddr F,Saddr F+20)]).
#[local] Abbreviation FB3 f := (ABase.mkABlock (ABase.ABFake 3) f (AFake_iface.fk_fsize 3)).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import ser_gz_raw_SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitFSAU A_serU32A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA CalleeI6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep ZBridge.
Local Open Scope Z_scope.
#[local] Abbreviation SetupW F f := ([(ac_sp F + -160, ac_sp F); (f, f+24); (shadow_of f, shadow_of f+36)]).
#[local] Abbreviation Saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :=
  (A_serfrSAU.ser_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
Definition storage (m : mem) (sp f : Z) (d : DS) : Prop :=
  (exists data, rw_cells psegsAUS m (f+24) [CB 480 data]) /\
  rw_cells psegsAUS m (shadow_of f) (A_serfrSAU.ser_shpat ++ repeat (C1 (Z_to_bv 8 0)) 28) /\
  (exists tmp, rw_cells psegsAUS m (sp+-152) [CB 40 tmp]) /\
  TrampSysStmtSAU.sys_cells m (DslZlibS.zt_sys (DState.d_t d)).
Section Setup.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  Hypothesis LAWS : LibRepA.lib_lawsA librep hp.
  Hypothesis HSM : FrameOccA.stack_malloc_occ6a (AMalloc_iface.AHEAP AI) 3.
  Local Notation HA := (AMalloc_iface.AHEAP AI).

  Local Lemma cb_window : forall m a sz bs off k,
    rw_cells psegsAUS m a [CB sz bs] -> (off+k<=sz)%nat ->
    exists piece, length piece=k /\ rw_cells psegsAUS m (a+Z.of_nat off) [CB k piece].
  Proof.
    intros m a sz bs off k H LIM. pose proof H as [[[LEN _] _] _]. change (length bs = sz) in LEN. subst sz.
    exists (firstn k (skipn off bs)). split; [rewrite length_firstn,length_skipn;lia|].
    exact (proj1 (proj2 (A_uwbodyFS.cb_split3 m a bs off k H LIM))).
  Qed.

  Local Lemma locals_of_junk : forall m f jk,
    rw_cells psegsAUS m (f+24) [CB 480 jk] ->
    exists tag err0, rw_cells psegsAUS m (f+80) [C1 tag] /\ rw_cells psegsAUS m (f+192) [C4 err0].
  Proof.
    intros m f jk J.
    destruct (cb_window m (f+24) 480 jk 56 1 J ltac:(lia)) as (bs & L & B).
    destruct (cb_window m (f+24) 480 jk 168 4 J ltac:(lia)) as (cs & LC & C).
    destruct bs as [|b [|b' bs]]; cbn in L; try discriminate.
    exists b, (le_bytes_to_word cs). split.
    - replace (f+80) with (f+24+Z.of_nat 56) by lia. destruct B as [[_ BA] WR]. exact (conj (conj (conj I I) BA) WR).
    - replace (f+192) with (f+24+Z.of_nat 168) by lia.
      destruct C as [[_ BC] WC]. split; [split; [exact (conj I I)|]|exact WC].
      cbn [cells_bytes cbytes] in BC |- *. rewrite ABytes.le4_of_bytes by exact LC. exact BC.
  Qed.

  Local Lemma real_slots : forall L RNG st LB m, HA L RNG st LB m -> CalleeI6a.rt_real_slots m.
  Proof.
    intros L RNG st LB m H. pose proof (AMalloc_iface.AI_rtcells AI _ _ _ _ _ H) as R.
    unfold ABase.artcells in R.
    repeat match type of R with _ /\ _ => let C := fresh "cell" in destruct R as [C R] end.
    split; [|split].
    - match goal with C : rw_cells _ _ AddrAUS.d__ZN14__interception11real_strlenE _ |- _ =>
        pose proof (bytes_at_rdn _ _ _ _ 0 8 (rw_cells_bytes_at _ _ _ _ C) ltac:(cbn; lia)) as D end.
      exact D.
    - assert (flags : rw_cells psegsAUS m (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + 248)
          [C8 (wz 0x101010101010101)]) by assumption.
      pose proof (bytes_at_rdn _ _ _ _ 3 1 (rw_cells_bytes_at _ _ _ _ flags) ltac:(cbn;lia)) as B.
      change (rdn psegsAUS m (wa ((AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + 248) + Z.of_nat 3)) 1 = Some (Z_to_le_bytes 1 1)).
      rewrite B. f_equal. apply STower.bytes_eq_of_unsigned'. vm_compute. reflexivity.
    - assumption.
  Qed.

  Local Lemma lib_at_dispatch : forall F RNG d st m0 c LA LBL errv f md,
    MemInvAo librep hp AI F RNG d st m0 c LA LBL errv ->
    HA (ac_L F) RNG (psa_m st) (FB3 f :: LBa F LA LBL) md ->
    A_serKeptA.ser_keepA (LBa F LA LBL) (Wret F) m0 md -> wmono psegsAUS m0 md ->
    (forall a, A_DSLC_LO <= a < A_DSLC_HI -> outside (Wret F) a) ->
    librep md d (pws c) LA LBL.
  Proof.
    intros F RNG d st m0 c LA LBL errv f md (_ & _ & _ & CH & _ & H0 & LR & _) H1 KP WM IMG.
    change (HA (ac_L F) RNG (psa_m st) (LBa F LA LBL) m0) in H0.
    assert (IN : forall b, In b LBL \/ In b (lib_arenaA LA) -> In (to_ablock b) (LBa F LA LBL)).
    { intros b B. apply In_LBa_l. apply in_or_app; right. apply in_or_app.
      destruct B; [right;assumption|left;eapply In_lib_arenaA;eassumption]. }
    apply (LibRepA.ll_frameA _ _ LAWS m0 md d (pws c) LA LBL LR); [|eapply arena_chain_blocks_ofA;exact CH].
    intros a A R. split; [|exact (WM _)].
    destruct R as [(b & H & B)|[(b & H & B)|D]].
    - apply KP; [assumption|eapply (A_serKeptA.ser_kept_blk _ _ (to_ablock b)); [apply IN;left;exact H|destruct b as [[p x] n]; exact B]].
    - apply KP; [assumption|eapply (A_serKeptA.ser_kept_blk _ _ (to_ablock b)); [apply IN;right;exact H|destruct b as [[p x] n]; exact B]].
    - destruct D as [D|(x & B & ->)]; [apply KP; [exact A|left;auto]|].
      assert (BB : exists p base n, In (ABase.mkABlock (ABase.ABHeap p) base n) (LBa F LA LBL) /\ base <= x < base+n).
      { destruct B as [([[p base] n] & H & B)|([[p base] n] & H & B)].
        all: exists p,base,n; split; [apply (IN (p,base,n)); tauto|exact B]. }
      clear B. destruct BB as (p & base & n & HB & B).
      pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ p base n H0 HB) as (_ & (_ & _ & _ & AL) & _ & _ & Z0 & _).
      pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ p base n H1 (or_intror HB)) as (_ & _ & _ & _ & Z1 & _).
      set (g := x/8-base/8).
      assert (G0 : 0 <= g) by (unfold g; Z.div_mod_to_equations; lia).
      assert (GN : 8*g<n) by (unfold g; Z.div_mod_to_equations; lia).
      replace (shadow_of x) with (AsanEmbed.shad base+g).
      + rewrite (Z0 g G0 GN), (Z1 g G0 GN). reflexivity.
      + unfold g,AsanEmbed.shad,shadow_of,SHB,AsanEmbed.ASHOFF.
        rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. lia.
  Qed.

  Local Lemma kept_setup : forall F K SPE RNG st LB me f,
    SAUSpInv.spctx_okSAU F K SPE -> HA (ac_L F) RNG st (FB3 f :: LB) me ->
    NoteKitA.lb_ablk LB -> ABase.ablk f (f+512) -> f mod 64=0 ->
    ABase.al_fake (ac_L F)<=f -> f+512 <= ABase.al_fake (ac_L F)+AFake_iface.FAKESZ ->
    forall x, 0 <= x < 2^64 -> A_serKeptA.ser_keptA LB (A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F)) x ->
    outside (SetupW F f) x.
  Proof.
    intros F K SPE RNG st LB me f CTX HAX BK AF F64 FI FE x XR KEEP.
    pose proof (proj1 CTX) as (_ & LO & ROOM & _).
    pose proof (@ATOP_lo rc) as TL. pose proof (@ATOP_hi rc) as TH.
    assert (SEP : forall b, In b LB -> f+512<=ABase.ab_addr b \/ ABase.ab_addr b+ABase.ab_size b<=f).
    { intros b IN. pose proof (AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HAX) as ND.
      inversion ND as [|? ? NIN _]; subst.
      apply (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ (FB3 f) b HAX (or_introl eq_refl) (or_intror IN)).
      intro E. apply NIN. rewrite E. exact IN. }
    destruct KEEP as [O|[(b & IN & B)|(a & (cl & base & n & IN & B) & ->)]].
    - unfold A_vnvA.vnv_entW in O. cbn [outside] in O |- *.
      clear - O ROOM FI FE F64. rewrite !ShzArithA.shadow_of_div in *.
      unfold AFake_iface.FAKESZ,ARM_STACK_A in *. repeat split; try exact I; Z.div_mod_to_equations; lia.
    - pose proof (BK _ IN) as AB. pose proof (SEP _ IN) as DJ. cbn [outside].
      clear - B AB AF DJ LO ROOM TL TH. rewrite ShzArithA.shadow_of_div.
      unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS,SHB,ARM_STACK_A in *. repeat split; try exact I; Z.div_mod_to_equations; lia.
    - pose proof (BK _ IN) as AB. pose proof (SEP _ IN) as DJ. cbn [ABase.ab_addr ABase.ab_size] in AB,DJ.
      cbn [outside]. clear - B AB AF DJ LO ROOM TL TH F64.
      rewrite !ShzArithA.shadow_of_div. unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS,SHB,ARM_STACK_A in *.
      repeat split; try exact I; Z.div_mod_to_equations; lia.
  Qed.

  Local Lemma globals_at_dispatch : forall W m0 md, glob_shzSAU m0 -> munch W m0 md -> wmono psegsAUS m0 md ->
    (forall a n, SHB <= a -> a+n <= shadow_of AddrAUS.img_hi -> disjoint_from W a n) ->
    GlobShzA.glob_shz_tabA md.
  Proof.
    intros W m0 md ((G & W1 & W2 & W3) & _) MU WM IMG.
    split.
    - apply Forall_forall; intros row IN. pose proof GlobShzA.asan_globals_rowsA as B.
      rewrite Forall_forall in G,B. destruct (B _ IN) as (RL & RH & _ & N).
      destruct (G _ IN) as [REL|Z0]; [left;exact REL|right].
      eapply A_uwbodyFS.shz_munch; [lia|exact N|exact Z0|exact MU|].
      apply IMG; rewrite ?ShzArithA.nshz_val by lia; rewrite !ShzArithA.shadow_of_div;
        pose proof (eq_refl : AddrAUS.img_hi mod 8 = 0); Z.div_mod_to_equations; lia.
    - split; [exact (wr_at_transport psegsAUS m0 md _ _ W1 WM)|].
      split; [exact (wr_at_transport psegsAUS m0 md _ _ W2 WM)|exact (wr_at_transport psegsAUS m0 md _ _ W3 WM)].
  Qed.

  Lemma dispatch : forall F K SPE RNG d st m0 c LA LBL errv (kind p n : Z)
    (ra gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32),
    1<=kind<=6 -> SAUSpInv.spctx_okSAU F K SPE -> fpA F RNG -> MemInvAo librep hp AI F RNG d st m0 c LA LBL errv ->
    SAU_ser_callS.PS_cells0SAU m0 F -> shz0 psegsAUS m0 (Saddr F) 20 ->
    evtF psegsAUS RNG
      (fun ms => exists (me md : mem) (f : Z) (hdr : word) (tag b10 b24 : byte)
           (err0 ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
        ms = MS (mkR ra' (wz (ac_sp F + -160)) gp (wz RATP_A) t0' t1' t2' (wz (ac_sp F)) (wz (ac_sp F + -160))
              (wz 5) a1' a2' a3' a4' a5' a6' a7' (wz (shadow_of f)) (wz f) (wz (Saddr F)) (wz p) (wz n)
              (wz (kind-1)) s8 (wz f) s10 (wz SHB) t3' t4' t5' t6') FR (wz A_serfrSAU.A_SER_DISP) fc None md (seg_rom psegsAUS)
        /\ gz_scalar_preSAU AI (ac_L F) (psa_m st) (FB3 f :: LBa F LA LBL) RNG (Saddr F) (shadow_of (Saddr F))
                (ac_sp F + -160) (ac_lo F) (ARM_STACK_A-160) [] md
        /\ 8352 <= ARM_STACK_A-160 /\ ac_sp F <= Saddr F /\ ATOP+4096<=ac_lo F /\ f mod 64=0
        /\ ABase.al_fake (ac_L F)<=f /\ f+512<=ABase.al_fake (ac_L F)+AFake_iface.FAKESZ
        /\ rng RNG f 512 /\ rng RNG (shadow_of f) 64
        /\ rw_cells psegsAUS md f [C8 hdr] /\ rw_cells psegsAUS md (f+504) [C8 (wz (AFake_iface.fflag (ac_L F) 3 f))]
        /\ rw_cells psegsAUS md (ac_sp F + -104) (Saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
        /\ Z.of_nat (cells_size (Saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)) = 104
        /\ MemRel.mapped md (shadow_of f) 64
        /\ rw_cells psegsAUS md (f+80) [C1 tag] /\ rw_cells psegsAUS md (f+192) [C4 err0]
        /\ rw_cells psegsAUS md (shadow_of f+10) [C1 b10] /\ rw_cells psegsAUS md (shadow_of f+24) [C1 b24]
        /\ A_serKeptA.ser_keepA (LBa F LA LBL) (Wret F) m0 md /\ wmono psegsAUS m0 md
        /\ librep md d (pws c) LA LBL /\ RtCellsA.rt_cellsA md /\ CalleeI6a.rt_real_slots md /\ GlobShzA.glob_shz_tabA md
        /\ storage md (ac_sp F) f d /\ stk_shz0 psegsAUS me (ac_sp F) ARM_STACK_A
        /\ munch ((ac_sp F-160,ac_sp F)::(A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F-160) ++ [(Saddr F,Saddr F+20)])) me md)
      (MS (mkR ra (wz (ac_sp F)) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz kind) (wz p) (wz n) (wz (Saddr F))
              a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz A_serfrSAU.A_DSL_SER) fc None m0 (seg_rom psegsAUS)).
  Proof.
    intros until fc. intros KIND CTX FP MO PS0 S_ZERO.
    pose proof (@ATOP_lo rc) as TL. pose proof (@ATOP_hi rc) as TH.
    pose proof (proj1 CTX) as (SP32 & LO & ROOM & AB & AB47 & _ & _ & _ & FKR & FKA & _ & _ & _ & _ & _ & _ & _ & FREE & _).
    pose proof (ASpKitFSAU.spctx_s1SAU F K SPE CTX) as (SPG & _).
    pose proof (ASpKitFSAU.spctx_speSAU F K SPE CTX) as (_ & _ & SPE47).
    pose proof (ASpKitFSAU.al_top_speSAU F K SPE CTX) as TOP.
    pose proof FP as (RST & RSTSH & RI & _ & RFK & _).
    pose proof MO as (_ & _ & _ & _ & _ & H0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RTC & _ & _ & _ & GLOB & _).
    change (HA (ac_L F) RNG (psa_m st) (LBa F LA LBL) m0) in H0.
    assert (BK : NoteKitA.lb_ablk (LBa F LA LBL)) by (eapply NoteKitA.lb_ablk_LBa; [exact H0|exact FKA]).
    assert (IM : AddrAUS.img_hi<=ac_lo F) by (clear - LO TL; lia).
    assert (SH : HIGHMEM_LO<=Saddr F) by (clear - LO TL ROOM; unfold ARM_STACK_A,SAU_S_OFF,HIGHMEM_LO in *; lia).
    assert (SE : Saddr F+24<=ABase.al_top (ac_L F) /\ Saddr F+24<=2^47)
      by (clear - SPG TOP SPE47; unfold SAU_S_OFF; destruct SPG; lia).
    assert (S8 : Saddr F mod 8=0) by (clear - SP32; unfold SAU_S_OFF; Z.div_mod_to_equations;lia).
    assert (RS : rng RNG (Saddr F) 20) by (eapply rng_sub; [exact RST|unfold SAU_S_OFF,ARM_STACK_A in *; lia|lia]).
    assert (RQS : rng RNG (shadow_of (Saddr F)) 3).
    { eapply rng_sub; [exact RSTSH| |]; rewrite !ShzArithA.shadow_of_div; clear - SE ROOM; unfold SAU_S_OFF,ARM_STACK_A in *;
       Z.div_mod_to_equations; lia. }
    assert (RFM : rng RNG (ac_sp F-160) 160) by
      (eapply rng_sub; [exact RST|unfold ARM_STACK_A in ROOM;lia|destruct SPG;lia]).
    apply A_serfrSAU.ser_evtF_join. eapply (SerializerGzipEntryAU.gz_site_entrySAU librep hp AI HSM); [exact CTX|exact FP|exact MO|].
    intros me f jr j0 j1 j2 jk y1 y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 y28 y29 y30 y31
       MU1 GR1 FK1 MI1 ST1 BASE1 UAR1 GOT1 ZERO F0 F64 AF FI FE HE ZF WF FR0 SAV0.
    cbv beta.
    pose proof (ABase.ablk_lin f (f+512) AF) as (FI0 & FPOS & FT & _).
    assert (RF : rng RNG f 512) by (destruct RFK as [R _];eapply rng_sub;[exact R|lia|lia]).
    assert (RQ : rng RNG (shadow_of f) 64).
    { destruct RFK as (_ & R & _). eapply rng_sub; [exact R| |];
        clear - FI FE F64; unfold AsanEmbed.shad,AsanEmbed.shlen,AsanEmbed.ASHOFF,shadow_of,SHB,AFake_iface.FAKESZ in *;
        rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia. }
    eapply A_serfrSAU.ser_setupA; try eassumption;
      try solve [clear - LO FT AB AB47 ROOM SP32; unfold ARM_STACK_A in ROOM; lia].
    intros md jr' b1 b2 b3 b4 ys7 MU2 WM2 MI2 HDR2 SHC2 FRA2 S7E.
    cbv beta. assert (ES7 : ys7=wz (kind-1)) by (apply bv_eq; rewrite S7E,!unsigned_lit by lia; apply Z.mod_small;lia). subst ys7.
    assert (H2 : HA (ac_L F) RNG (psa_m st) (FB3 f :: LBa F LA LBL) md).
    { eapply AMalloc_iface.AI_frame; [exact HE|exact MU2|exact WM2|].
      unfold AMalloc_iface.aclient_range,AMalloc_iface.aclient_app_range.
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
      - left;left. unfold ARM_STACK_A in ROOM. split; lia.
      - right;left. exists (FB3 f). split; [left;reflexivity|]. change (f<=f /\ f+(f+24-f)<=f+512). split;lia.
      - right;right;right;right. exists 3,f,(AFake_iface.fk_fsize 3). split; [left;reflexivity|].
        change (f <= 8*(shadow_of f-AsanEmbed.ASHOFF) /\
          8*(shadow_of f-AsanEmbed.ASHOFF)+8*(shadow_of f+36-shadow_of f)<=f+512).
        clear - F64. rewrite ShzArithA.shadow_of_div. unfold SHB,AsanEmbed.ASHOFF; Z.div_mod_to_equations;lia. }
    assert (RT2 : RtCellsA.rt_cellsA md) by (eapply RtCellsHeapA.rt_cellsA_heap; [exact H0|exact H2|exact RTC]).
    pose proof RT2 as (B2 & U2 & UG2 & _).
    assert (LK2 : NoteKitA.lb_ablk (FB3 f::LBa F LA LBL)) by (intros b [<-|IN]; [exact AF|apply BK;exact IN]).
    assert (FREE2 : FrameOccA.sm_free (ac_L F) (FB3 f::LBa F LA LBL) 0) by
      (apply A_serKeptA.sm_free_consA; [lia|apply NoteKitA.sm_free_LBa;exact FREE]).
    assert (WM : wmono psegsAUS m0 md) by (eapply wmono_trans; [exact (ShadowKitA.wmono_grow psegsAUS _ _ GR1)|exact WM2]).
    assert (KP : A_serKeptA.ser_keepA (LBa F LA LBL) (A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F)) m0 md).
    { eapply A_serKeptA.ser_keep_stepA; [|exact MU2|].
      - intros x XR KX. eapply A_serKeptA.ser_kept_eq; eassumption.
      - eapply kept_setup; eassumption. }
    assert (KR : A_serKeptA.ser_keepA (LBa F LA LBL) (Wret F) m0 md).
    { intros x XR KX. apply KP; [exact XR|]. eapply A_serKeptA.ser_kept_sub; [|exact KX].
      intros z OZ. cbn [A_vnvA.vnv_entW outside app] in OZ |- *. tauto. }
    pose proof (A_serKeptA.ser_keep_munchA _ _ _ _ KP) as MU.
    assert (IMG : forall a n, SHB<=a -> a+n<=shadow_of AddrAUS.img_hi ->
       disjoint_from (A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F)) a n).
    { intros a k B E. cbn [A_vnvA.vnv_entW disjoint_from].
      clear - B E FKR ROOM LO TL TH.
      rewrite !ShzArithA.shadow_of_div in *. unfold ABase.ablk,ABase.KLS,ABase.AIMG_HI,SHB,AFake_iface.FAKESZ,ARM_STACK_A in *.
      repeat split; try exact I; Z.div_mod_to_equations; lia. }
    assert (GS : GlobShzA.glob_shz_tabA md) by exact (globals_at_dispatch _ m0 md GLOB MU WM IMG).
    assert (LR2 : librep md d (pws c) LA LBL).
    { eapply lib_at_dispatch; [exact MO|exact H2|exact KR|exact WM|].
      intros a B. eapply A_serKeptA.ser_img_outA; [exact SH|exact IM|lia|unfold ARM_STACK_A in ROOM;lia|lia|exact FKR|].
      left; unfold A_DSLC_LO,A_DSLC_HI in B; lia. }
    assert (SD : disjoint_from (A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F)) (Saddr F) 20 /\
      disjoint_from (A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F)) (shadow_of (Saddr F)) 3).
    { cbn [A_vnvA.vnv_entW disjoint_from]. clear - FKR LO ROOM SP32 TL TH SE.
      rewrite !ShzArithA.shadow_of_div. unfold ABase.ablk,ABase.KLS,ABase.AIMG_HI,SHB,AFake_iface.FAKESZ,ARM_STACK_A,SAU_S_OFF in *.
      repeat split; try exact I; Z.div_mod_to_equations;lia. }
    destruct SD as (SDA & SDB).
    assert (SC : A_serU32A.scellsA md (Saddr F) []).
    { unfold A_serU32A.scellsA. rewrite firstn_nil. eapply rw_cells_transport; [exact PS0|exact MU|exact WM|exact SDA]. }
    assert (SN : nshz (Saddr F) 20=3%nat) by
      (apply Nat2Z.inj; rewrite ShzArithA.nshz_val by (unfold HIGHMEM_LO in SH;lia); clear - S8; Z.div_mod_to_equations; lia).
    assert (QS0 : bytes_at psegsAUS md (shadow_of (Saddr F)) (repeat (Z_to_bv 8 0) 3)).
    { unfold shz0,u8ro in S_ZERO. rewrite SN in S_ZERO. eapply bytes_at_transport; [exact S_ZERO|exact MU|exact SDB]. }
    assert (ZD : stk_shz0 psegsAUS md (ac_sp F + -160) (ARM_STACK_A-160)).
    { unfold stk_shz0 in ZERO |- *. eapply ASpPresSAU.shz0_munchA; [|exact MU2|].
      - eapply ShadowKitA.shz0_sub; [| | | | |exact ZERO]; unfold ARM_STACK_A in *; lia.
      - cbn [disjoint_from]. clear - AF FT F64 LO ROOM AB AB47 TL TH.
        rewrite ShzArithA.nshz_val by (unfold ARM_STACK_A in *; lia). rewrite !ShzArithA.shadow_of_div.
        unfold ABase.ablk,ABase.KLS,ABase.AIMG_HI,SHB,ARM_STACK_A in *.
        repeat split;try exact I; Z.div_mod_to_equations;lia. }
    assert (PRE : gz_scalar_preSAU AI (ac_L F) (psa_m st) (FB3 f::LBa F LA LBL) RNG (Saddr F) (shadow_of (Saddr F))
         (ac_sp F + -160) (ac_lo F) (ARM_STACK_A-160) [] md).
    { unfold gz_scalar_preSAU.
      do 29 (split; [first [assumption | reflexivity |
          solve [eapply A_vnvA.vnv_stk_wmono; [exact ST1|exact WM2|exact IM]] |
          solve [clear - S8 SE SP32 LO ROOM SH AB AB47 SPG TOP; unfold ARM_STACK_A,SAU_S_OFF in *; destruct SPG; Z.div_mod_to_equations; lia]]|]).
      exact RQS. }
    assert (NAR : munch ((ac_sp F-160,ac_sp F)::(A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F-160) ++ [(Saddr F,Saddr F+20)])) me md).
    { intros x O. apply MU2. cbn [app A_vnvA.vnv_entW outside] in O |- *.
      clear - O FI FE F64. rewrite !ShzArithA.shadow_of_div in *. unfold AFake_iface.FAKESZ in *.
      repeat split;try exact I; Z.div_mod_to_equations;lia. }
    pose proof (GzqRepCellsP.rw_cells_slice psegsAUS md f _ 0 1 HDR2) as HD.
    cbn [firstn skipn cells_size Z.of_nat] in HD; rewrite Z.add_0_r in HD.
    pose proof (GzqRepCellsP.rw_cells_slice psegsAUS md f _ 4 1 HDR2) as FL.
    pose proof (GzqRepCellsP.rw_cells_slice psegsAUS md f _ 3 1 HDR2) as J.
    change (rw_cells psegsAUS md (f+24) [CB 480 jk]) in J.
    destruct (locals_of_junk md f jk J) as (tag & err0 & TAG & ERR).
    pose proof (GzqRepCellsP.rw_cells_slice psegsAUS md (shadow_of f) _ 10 1 SHC2) as SH10.
    pose proof (GzqRepCellsP.rw_cells_slice psegsAUS md (shadow_of f) _ 24 1 SHC2) as SH24.
    assert (MAP : MemRel.mapped md (shadow_of f) 64).
    { intros x X. eapply NoteKitA.cells_someA; [exact SHC2|rewrite ShzArithA.shadow_of_div; unfold SHB; lia|exact X]. }
    assert (STORE : storage md (ac_sp F) f d).
    { split;[exists jk;exact J|]. split;[exact SHC2|]. split.
      - exists jr'. pose proof (GzqRepCellsP.rw_cells_slice psegsAUS md (ac_sp F+-160) _ 1 1 FRA2) as Htmp.
        replace (ac_sp F + -152) with (ac_sp F + -160 + 8) by lia. exact Htmp.
      - eapply SysCellsP.sys_cells_magree; [exact (DrvAgree.magree_of_munch _ _ _ _ MU WM)| |].
        + intros x B. unfold TrampSysStmt.PLAN_TAB,TrampSysStmt.SYS_END in B.
          cbn [A_vnvA.vnv_entW outside fst snd]. clear - B FKR ROOM LO TL TH.
          unfold ABase.ablk,ABase.KLS,ABase.AIMG_HI,SHB,AFake_iface.FAKESZ,ARM_STACK_A in *.
          rewrite !ShzArithA.shadow_of_div. unfold SHB. repeat split;try exact I;Z.div_mod_to_equations;lia.
        + unfold MemInvAo in MO. repeat match type of MO with _ /\ _ => let H := fresh in destruct MO as [H MO] end; assumption. }
    assert (SV : rw_cells psegsAUS md (ac_sp F + -104) (Saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
    { lazymatch type of FRA2 with rw_cells _ _ _ (?a::?b::?c::?tail) =>
        apply (NoteKitA.rw_cells_app _ _ _ [a;b;c] tail) in FRA2 as [_ V] end.
      replace (ac_sp F + -104) with (ac_sp F + -160 + 56) by lia. exact V. }

    exists me,md,f. eexists.
    exists tag. eexists. eexists.
    exists err0,y1,y5,y6,y7,b1,b2,b3,b4,y15,y16,y17,y28,y29,y30,y31.
    split; [reflexivity|]. split; [exact PRE|].
    split; [unfold ARM_STACK_A; lia|]. split; [unfold SAU_S_OFF; lia|]. split; [exact LO|].
    split; [exact F64|]. split; [exact FI|]. split; [exact FE|]. split; [exact RF|]. split; [exact RQ|].
    split; [exact HD|]. split; [exact FL|]. split; [exact SV|]. split; [reflexivity|]. split; [exact MAP|].
    split; [exact TAG|]. split; [exact ERR|]. split; [exact SH10|]. split; [exact SH24|].
    split; [exact KR|]. split; [exact WM|]. split; [exact LR2|]. split; [exact RT2|].
    split; [eapply real_slots; exact H2|]. exact (conj GS (conj STORE (conj ZERO NAR))).
  Qed.
End Setup.
