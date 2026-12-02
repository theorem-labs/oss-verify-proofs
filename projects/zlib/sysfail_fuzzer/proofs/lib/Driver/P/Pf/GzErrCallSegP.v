(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS GzErrorRun GzRunFacts GzReadRun GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzKeepSeqP GzBmapLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzErrNullP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation PS := DPSImg.psegsS.
#[local] Abbreviation SB := AddrPS.d_fabsent.

 
Lemma gzerr_req_ok : forall (g : gzst) (s : list Z), GzPathS.gz_path_ok g -> Z.of_nat (length s) <= 40 ->
  forall b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g s)).
Proof.
  intros g s HP HL b. unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in HP. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT, gz_msg_size.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpec.LIBREQ_MAX. lia.
Qed.

 
Lemma gzerr_h_sys : forall garb (g : gzst) err msg (gh : ZHooksS.zgS) (a : gzst) (gh' : ZHooksS.zgS),
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg gh = Prog.MRet (a, gh') -> ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh.
Proof.
  intros garb g err msg gh a gh' E.
  unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h in E.
  destruct (gz_msg_freed g) as [b|]; destruct msg as [s|]; try destruct (err =? ZIface.Z_MEM_ERROR);
    cbn -[gz_error_m gz_msg_size] in E;
    unfold ZIface.sret, ZHooksS.tramp_alloc in E; cbn -[gz_error_m gz_msg_size] in E;
    repeat match type of E with context [if ?c then _ else _] => destruct c end;
    cbn -[gz_error_m gz_msg_size] in E;
    injection E as _ <-; reflexivity.
Qed.

 
Lemma gzerr_h_errno : forall garb (g : gzst) err msg (gh : ZHooksS.zgS) (a : gzst) (gh' : ZHooksS.zgS),
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg gh = Prog.MRet (a, gh') ->
  ZHooksS.gs_errno gh' = ZHooksS.gs_errno gh \/ ZHooksS.gs_errno gh' = 12.
Proof.
  intros garb g err msg gh a gh' E.
  unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h in E.
  destruct (gz_msg_freed g) as [b|]; destruct msg as [s|]; try destruct (err =? ZIface.Z_MEM_ERROR);
    cbn -[gz_error_m gz_msg_size] in E;
    unfold ZIface.sret, ZHooksS.tramp_alloc in E; cbn -[gz_error_m gz_msg_size] in E;
    repeat match type of E with context [if ?c then _ else _] => destruct c end;
    cbn -[gz_error_m gz_msg_size] in E;
    injection E as _ <-; first [left; reflexivity | right; reflexivity].
Qed.

 
Lemma gzerr_granted_ge : forall es t gr own b, 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
  GzRunS.gz_events_ok t own gr es -> In b (GzRunS.gz_granted es) -> t <= Z.of_N b.
Proof.
  induction es as [|e es IH]; intros t gr own b Ht Hb EV Hin; [cbn in Hin; contradiction|].
  destruct e as [b' n'|i|b']; cbn [GzRunS.gz_granted GzRunS.gz_events_ok GzRunS.gz_ntick] in Hb, EV, Hin.
  - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 1 t Ht ltac:(lia)) as E1.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks] in E1.
    destruct EV as [Eb EV]. rewrite E1 in EV. destruct Hin as [Hin|Hin].
    + subst b b'. rewrite Z2N.id by lia. lia.
    + pose proof (IH (t + Z.of_nat 1) (b' :: gr) own b ltac:(lia) ltac:(lia) EV Hin). lia.
  - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 1 t Ht ltac:(lia)) as E1.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks] in E1.
    destruct EV as [_ EV]. rewrite E1 in EV. pose proof (IH (t + Z.of_nat 1) gr own b ltac:(lia) ltac:(lia) EV Hin). lia.
  - destruct EV as [_ EV]. exact (IH t gr own b Ht ltac:(lia) EV Hin).
Qed.

 
Lemma gzerr_kept_fresh : forall es t own b, 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
  GzRunS.gz_events_ok t own [] es -> In b (GzRunS.gz_kept own es) -> In b own \/ t <= Z.of_N b.
Proof.
  intros es t own b Ht Hb EV Hin.
  destruct (GzRunFacts.gz_kept_incl es own b Hin) as [H|H]; [left; exact H|].
  right. exact (gzerr_granted_ge es t [] own b Ht Hb EV H).
Qed.

Section GzErrCallSeg.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> (word -> option byte) -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> (word -> option byte) -> (word -> option byte) -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : (word -> option byte) -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : (word -> option byte) -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : (word -> option byte) -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZERROR_STACK_S : Z.

  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc PS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

   
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc PS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc PS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME PS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc PS prelro0S.
  Hypothesis TLSB0 : @GzCallP.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT PS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis BMAPIN : GzCallP.BMAP_IN bmapS.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
   
  Hypothesis HGERR : @GzOpenS.gz_error_spec_s_stmtD rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
    str_out RATPS prelro0S rclientS AddrPS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.

   
  Lemma cpre_alloc : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z),
    cpre D TICKS m st d LB LBL ra sp tp fc lo B -> 0 <= DState.d_alloc_n d /\ DState.d_alloc_n d + TICKS < 2^31.
  Proof.
    intros D TICKS m st d LB LBL ra sp tp fc lo B (_ & (_ & _ & _ & _ & _ & _ & _ & _ & HAN & HAT & _)).
    exact (conj HAN HAT).
  Qed.

   
  Lemma cpre_blocks : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z),
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    lbl_relS (DState.d_blocks d) LBL /\ List.NoDup (map fst (DState.d_blocks d))
    /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d).
  Proof.
    intros D TICKS m st d LB LBL ra sp tp fc lo B ((_ & HL & HND & _) & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (HLT & _))).
    exact (conj HL (conj HND HLT)).
  Qed.

   
  Lemma frame_not_xsys : forall (D TICKS fk : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra sp tp : word) (fc : bv 32) (lo B : Z), fk <= D ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    forall a, bv_unsigned sp - fk <= a < bv_unsigned sp -> ~ GzCallP.gz_xsys SB sched_fp tp a.
  Proof using GZ_SCHED_BELOW.
    intros D TICKS fk m st d LB LBL ra sp tp fc lo B HD
      ((_ & _ & _ & _ & _ & (_ & ST & LOD & _ & SAP & _) & (_ & EAP & _) & _ & HATOP & _) & _) a Ha.
    pose proof (@ATOP_lo rc) as HA0. unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *.
    intros [H|[H|H]]; [lia| lia|]. pose proof (GZ_SCHED_BELOW _ H). lia.
  Qed.

   
  Lemma bmap_below : forall st LB LBL m bl b k, RHEAP st (LB ++ LBL) m -> bmapS bl LBL b = Some k ->
    0 <= blk_addr k /\ blk_addr k + blk_size k <= ATOP.
  Proof using BMAPIN GZ_RHEAP_BELOW.
    intros st LB LBL m bl b k H Hk.
    destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k H (in_or_app _ _ _ (or_intror (BMAPIN _ _ _ _ Hk)))) as (A0 & S0 & A1).
    lia.
  Qed.

   
  Lemma in_heap_lbl : forall bl LB LBL g,
    GzStateP.gz_in_heap (bmapS bl LBL) g (LB ++ LBL) -> GzStateP.gz_in_heap (bmapS bl LBL) g LBL.
  Proof using BMAPIN.
    intros bl LB LBL g (ND & IN & ID). split; [exact ND|]. split; [| exact ID].
    intros b Hb. destruct (IN b Hb) as (k & Lk & _). exists k. split; [exact Lk| exact (BMAPIN bl LBL b k Lk)].
  Qed.

  

  Lemma cpost_client_keep : forall (sp tp : word) (LB LBL : list block) (X : Z -> Prop) (lo : Z) (m : mem) (st1 : PState)
      (d1 : DS) (m1 : mem) (LBL1 : list block) (fc1 : bv 32) (B a : Z),
    cpost sp tp LB LBL X lo m st1 d1 m1 LBL1 fc1 B -> 0 <= a < 2^64 -> rclientS (LB ++ LBL) (bv_unsigned sp) a ->
    ~ X a -> ~ GzCallP.gz_xsys SB sched_fp tp a -> m1 (Mem.wa a) = m (Mem.wa a).
  Proof using GZ_RPRES_CLIENT.
    intros sp tp LB LBL X lo m st1 d1 m1 LBL1 fc1 B a ((_ & _ & _ & _ & _ & RP & _) & _) Ha HC HX HS.
    exact (proj1 (GZ_RPRES_CLIENT _ _ _ _ _ a RP Ha HC ltac:(intros [H|H]; [exact (HX H)| exact (HS H)]))).
  Qed.

   
  Theorem gz_error_call_segP : forall {Bt : Type} (k : gzst -> GH -> ZIface.SM ZHooksS.zgS Bt)
      (err : Z) (msg : option (list Z)) (n2 j2 : Z) (own2 : gzst -> list N) (R2 : gzst -> Bt -> list N -> Prop)
      (D TICKS fk : Z) (m0 m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (rac ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (lo B q p : Z) (g : gzst) (cs : list cell)
      (Q : Bt * DS -> PState -> machine_state -> Prop),
     
    cpre D TICKS m0 st d LB LBL rac (Z_to_bv 64 q) tp fc lo B -> 0 <= q < 2^64 ->
    0 <= fk -> fk mod 16 = 0 -> 0 <= GZERROR_STACK_S -> GZERROR_STACK_S + fk <= D -> GzOpenS.GZERROR_TICKS <= TICKS ->
    bv_unsigned sp = q - fk -> bv_unsigned ra mod 2 = 0 ->
    Frame.munch [(q - fk, q)] m0 m -> Frame.wmono PS m0 m -> mem_inv PS m -> stk PS m lo (q - fk) ->
    rw_cells PS m (q - fk) cs -> Z.of_nat (cells_size cs) = fk ->
     
    bv_unsigned a0 = p -> bv_signed a1 = err -> gz_s32 err ->
    match msg with
    | None => bv_unsigned a2 = 0
    | Some s => GzOpenS.cstr PS str_out m (bv_unsigned a2) s /\ 0 < bv_unsigned a2 /\ Z.of_nat (length s) <= 40
                /\ exists slack : list byte, GzOpenS.msg_slack PS m (bv_unsigned a2) s slack
                     /\ GzOpenS.kept_ro PS SB sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a2)
                          (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                     /\ GzOpenS.msg_avoids_x (bmapS (DState.d_blocks d) LBL) p g (bv_unsigned a2)
                          (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                     /\ bv_unsigned a2 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47
    end ->
    GzPathS.gz_path_ok g ->
    GzStateP.gzrep PS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadRun.gz_msgok g -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
     
    (forall g1 kept, (Permutation (gz_blks g1) kept /\ exists alloc, g1 = gz_error_m g err msg alloc) ->
       GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (k g1) (own2 g1) (R2 g1)) ->
    (forall g1, GzRunFacts.gz_lfr ZHooksD.G0 (k g1)) ->
     
    (forall (g1 : gzst) (d1 : DS) (st1 : PState) (m1 : mem) (LBL1 : list block) (F1 : bvmap 5 word) (fc1 : bv 32)
            (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       (exists alloc, g1 = gz_error_m g err msg alloc) ->
       (forall r, bv_unsigned r <> 10 ->
          LinuxProcessSemantics.Riscv.Sem.reg_get F1 r = LinuxProcessSemantics.Riscv.Sem.reg_get F r) ->
       cpost sp tp LB LBL (GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g) lo m st1 d1 m1 LBL1 fc1 B ->
       GzCallP.gz_bkeep d d1 LBL (GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g) ->
       GzCallP.gz_lkeep bmapS d d1 LBL LBL1 ->
       GzOpenS.gz_error_lookup_keep g d d1 ->
       GzStateP.gzrep PS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
       GzStateP.gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 LBL1 ->
       rw_cells PS m1 (q - fk) cs ->
       DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + GzOpenS.GZERROR_TICKS ->
       DslZlibS.zt_sys (DState.d_t d1) = DslZlibS.zt_sys (DState.d_t d) ->
       (-2^31 <= DslZlibS.zt_errno (DState.d_t d) < 2^31 -> -2^31 <= DslZlibS.zt_errno (DState.d_t d1) < 2^31) ->
       GzKeepSeqP.gz_oldkeep d d1 ->
       (forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b) ->
       implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k g1) d1) st1 Q
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6')
             F1 (ret_pc ra) fc1 None m1 (seg_rom PS))) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err msg) (fun g1 => k g1 hk)) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom PS)).
  Proof using BMAPIN LOOKUP GZ_PRELRO_FRAME GZ_RAUXV_FRAME GZ_RCLIENT_ABOVE GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RPRES_CLIENT
    GZ_SCHED_BELOW GZ_SCHED_FRAME HGERR TLSB0.
    intros Bt k err msg n2 j2 own2 R2 D TICKS fk m0 m st d LB LBL rac ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B q p g cs Q
           PRE Q64 FK0 FK16 GS0 GSD GTK HSP RA2 MU WM MI ST FR FRS Ha0 Ha1 Herr HMSG HPO REP IH MOK SW RL2 LF2 CONT.
    assert (USQ : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof PRE as PRE'.
    destruct PRE' as ((HRH & _ & _ & _ & _ & (_ & _ & LOD & _ & _ & _) & _ & _ & HATOP & _) & (_ & SP16 & _)).
    rewrite USQ in LOD, SP16.
     
    pose proof REP as REP'. destruct REP' as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1
                                              & pad2 & zr1 & zr2 & (kS & LkS & AkS & SkS) & _).
    destruct (bmap_below st LB LBL m0 _ _ _ HRH LkS) as (KS0 & KS1).
     
    assert (CPK : cpre GZERROR_STACK_S GzOpenS.GZERROR_TICKS m st d LB LBL ra sp tp fc lo B).
    { pose proof (@GzErrNullP.cpre_lower rc RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                    GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0
                    D TICKS fk GZERROR_STACK_S GzOpenS.GZERROR_TICKS m0 m st d LB LBL rac ra (Z_to_bv 64 q) tp fc lo B
                    FK0 GS0 ltac:(lia) GTK PRE) as C.
      rewrite USQ in C. rewrite (GzErrNullP.word_of_unsigned sp (q - fk) HSP). apply C.
      - intros x Hx. exact (GzErrNullP.munch1w m0 m (q - fk) q x MU Hx).
      - exact (GzErrNullP.magree1 m0 m (q - fk) q MU WM).
      - exact WM.
      - exact MI.
      - exact ST.
      - replace (q - fk) with (q + (- (fk / 16)) * 16) by (pose proof (Z.div_mod fk 16 ltac:(lia)); lia).
        rewrite Z.mod_add by lia. exact SP16.
      - exact RA2. }
     
    assert (HREQ : forall sm, msg = Some sm -> forall b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g sm))).
    { intros sm E b. subst msg. destruct HMSG as (_ & _ & HL & _). exact (gzerr_req_ok g sm HPO HL b). }
    pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g err msg (gz_blks g) MOK (Permutation_refl _) HREQ) as RL1.
    destruct (RL1 (ZHooksS.gs0 d) SW) as (ar & gr & esr & E1 & L1 & _ & _ & EV1 & T1 & N1 & _ & _ & _ & (PK & alloc & Ear)).
    eapply (GzLiftSeqP.gzl_seq raw_malloc raw_free PS gzst Bt ZHooksD.G0
              (fun hk => GzErrorS.gz_error_h hk g err msg) k d 1 1 n2 j2 (gz_blks g) _ own2 R2 st _ Q _ SW RL1 RL2 LF2).
    -  
      destruct (cpre_blocks _ _ _ _ _ _ _ _ _ _ _ _ _ CPK) as (HLR & HND & HLT).
      destruct (cpre_alloc _ _ _ _ _ _ _ _ _ _ _ _ _ CPK) as (HAN & HAT).
       
      eapply (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free PS gzst ZHooksD.G0
                (fun hk => GzErrorS.gz_error_h hk g err msg) 1 d (gz_blks g) st _ _ ar gr esr E1).
      + cbn [ZHooksS.gs_log ZHooksS.gs0] in L1. rewrite app_nil_r in L1. exact L1.
      + cbn [ZHooksS.gs_tick ZHooksS.gs0] in EV1. exact EV1.
      + exact N1.
      + destruct IH as (NDg & _). apply NoDup_ListNoDup in NDg. exact NDg.
      + intros b Hb. destruct IH as (_ & INg & _). destruct (INg b Hb) as (kb & Lk & _).
        exact (GzKeepSeqP.lookup_some_in_k _ _ _ (LOOKUP _ _ _ _ HLR Lk)).
      + exact HND.
      + exact HLT.
      + exact HAN.
      + unfold GzOpenS.GZERROR_TICKS in HAT. lia.
      + eapply GzLiftSeqP.gzl_implM_leaves;
        [| exact (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free gzst ZHooksD.G0 _ d ar gr E1)].
      exact (HGERR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m st d LB LBL p g err msg lo B Ha0 Ha1 Herr HMSG HPO REP (in_heap_lbl _ _ _ _ IH) CPK).
    -  
      intros a1r d1 st1 ms1 [[HPD (Ea & Esch & Ecfg & Ealloc & Esys & Eerr)] OLDK].
      cbn [fst snd] in Ea, Esch, Ecfg, OLDK. subst a1r.
       
      assert (ERR : -2^31 <= DslZlibS.zt_errno (DState.d_t d) < 2^31 -> -2^31 <= DslZlibS.zt_errno (DState.d_t d1) < 2^31).
      { intros HE. rewrite Eerr.
        destruct (gzerr_h_errno ZHooksD.G0 g err msg (ZHooksS.gs0 d) ar gr E1) as [X|X]; rewrite X;
          cbn [ZHooksS.gs_errno ZHooksS.gs0]; lia. }
       
      assert (ALC : DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + GzOpenS.GZERROR_TICKS).
      { destruct (cpre_alloc _ _ _ _ _ _ _ _ _ _ _ _ _ CPK) as (HAN & HAT).
        rewrite Ealloc, T1. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        unfold GzOpenS.GZERROR_TICKS in *.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
      assert (SYS : DslZlibS.zt_sys (DState.d_t d1) = DslZlibS.zt_sys (DState.d_t d)).
      { rewrite Esys. exact (gzerr_h_sys ZHooksD.G0 g err msg (ZHooksS.gs0 d) ar gr E1). }
       
      assert (FRESH : forall b, In b (gz_blks ar) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b).
      { intros b Hb. destruct (cpre_alloc _ _ _ _ _ _ _ _ _ _ _ _ _ CPK) as (HAN & HAT).
        cbn [ZHooksS.gs_tick ZHooksS.gs0] in EV1.
        apply (gzerr_kept_fresh esr (DState.d_alloc_n d) (gz_blks g) b HAN);
          [unfold GzOpenS.GZERROR_TICKS in HAT; lia| exact EV1|].
        exact (Permutation_in _ PK Hb). }
      destruct HPD as (F1 & fc1 & FRG & HPOST & HLK).
      destruct HPOST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1
                         & LBL1 & EMS & CP & BK & LK & REP1 & IH1).
      subst ms1. cbn [snd] in HLK.
      assert (FR1 : rw_cells PS m1 (q - fk) cs).
      { apply (GzErrNullP.keep_frame RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS GZ_RPRES_CLIENT
                 GZ_RCLIENT_ABOVE LB LBL sp tp _ lo m st1 d1 m1 LBL1 fc1 B (q - fk) cs CP HSP); [| exact FR].
        intros a Ha. rewrite FRS in Ha. split.
        - unfold GzOpenS.gz_error_x. intros [H|[H|(b & _ & (b' & k' & _ & Lk' & Hk'))]]; [lia| lia|].
          destruct (bmap_below st LB LBL m0 _ _ _ HRH Lk') as (K0 & K1). lia.
        - exact (frame_not_xsys D TICKS fk m0 st d LB LBL rac (Z_to_bv 64 q) tp fc lo B ltac:(lia) PRE a
                   ltac:(rewrite USQ; lia)). }
      exact (CONT ar d1 st1 m1 LBL1 F1 fc1 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
               (ex_intro _ alloc Ear) FRG CP BK LK HLK REP1 IH1 FR1 Esch Ecfg ALC SYS ERR OLDK FRESH).
  Qed.

  

  Theorem gz_error_call_segP_next : forall {Bt : Type} (k : gzst -> GH -> ZIface.SM ZHooksS.zgS Bt)
      (err : Z) (msg : option (list Z)) (n2 j2 : Z) (own2 : gzst -> list N) (R2 : gzst -> Bt -> list N -> Prop)
      (fk : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (lo B q p : Z) (g : gzst) (cs : list cell)
      (Q : Bt * DS -> PState -> machine_state -> Prop),
     
    cpre GZERROR_STACK_S GzOpenS.GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
    bv_unsigned sp = q - fk ->
    rw_cells PS m (q - fk) cs -> Z.of_nat (cells_size cs) = fk ->
    (forall a, q - fk <= a < q ->
       ~ GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g a /\ ~ GzCallP.gz_xsys SB sched_fp tp a) ->
     
    bv_unsigned a0 = p -> bv_signed a1 = err -> gz_s32 err ->
    match msg with
    | None => bv_unsigned a2 = 0
    | Some s => GzOpenS.cstr PS str_out m (bv_unsigned a2) s /\ 0 < bv_unsigned a2 /\ Z.of_nat (length s) <= 40
                /\ exists slack : list byte, GzOpenS.msg_slack PS m (bv_unsigned a2) s slack
                     /\ GzOpenS.kept_ro PS SB sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a2)
                          (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                     /\ GzOpenS.msg_avoids_x (bmapS (DState.d_blocks d) LBL) p g (bv_unsigned a2)
                          (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                     /\ bv_unsigned a2 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47
    end ->
    GzPathS.gz_path_ok g ->
    GzStateP.gzrep PS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadRun.gz_msgok g -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    (forall g1 kept, (Permutation (gz_blks g1) kept /\ exists alloc, g1 = gz_error_m g err msg alloc) ->
       GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (k g1) (own2 g1) (R2 g1)) ->
    (forall g1, GzRunFacts.gz_lfr ZHooksD.G0 (k g1)) ->
    (forall (g1 : gzst) (d1 : DS) (st1 : PState) (m1 : mem) (LBL1 : list block) (F1 : bvmap 5 word) (fc1 : bv 32)
            (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       (exists alloc, g1 = gz_error_m g err msg alloc) ->
       (forall r, bv_unsigned r <> 10 ->
          LinuxProcessSemantics.Riscv.Sem.reg_get F1 r = LinuxProcessSemantics.Riscv.Sem.reg_get F r) ->
       cpost sp tp LB LBL (GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g) lo m st1 d1 m1 LBL1 fc1 B ->
       GzCallP.gz_bkeep d d1 LBL (GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g) ->
       GzCallP.gz_lkeep bmapS d d1 LBL LBL1 ->
       GzOpenS.gz_error_lookup_keep g d d1 ->
       GzStateP.gzrep PS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
       GzStateP.gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 LBL1 ->
       rw_cells PS m1 (q - fk) cs ->
       DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + GzOpenS.GZERROR_TICKS ->
       DslZlibS.zt_sys (DState.d_t d1) = DslZlibS.zt_sys (DState.d_t d) ->
       (-2^31 <= DslZlibS.zt_errno (DState.d_t d) < 2^31 -> -2^31 <= DslZlibS.zt_errno (DState.d_t d1) < 2^31) ->
       GzKeepSeqP.gz_oldkeep d d1 ->
       (forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b) ->
       implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k g1) d1) st1 Q
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6')
             F1 (ret_pc ra) fc1 None m1 (seg_rom PS))) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err msg) (fun g1 => k g1 hk)) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom PS)).
  Proof using BMAPIN LOOKUP GZ_RCLIENT_ABOVE GZ_RPRES_CLIENT HGERR.
    intros Bt k err msg n2 j2 own2 R2 fk m st d LB LBL ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B q p g cs Q
           CPK HSP FR FRS HFX Ha0 Ha1 Herr HMSG HPO REP IH MOK SW RL2 LF2 CONT.
    assert (HREQ : forall sm, msg = Some sm -> forall b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g sm))).
    { intros sm E b. subst msg. destruct HMSG as (_ & _ & HL & _). exact (gzerr_req_ok g sm HPO HL b). }
    pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g err msg (gz_blks g) MOK (Permutation_refl _) HREQ) as RL1.
    destruct (RL1 (ZHooksS.gs0 d) SW) as (ar & gr & esr & E1 & L1 & _ & _ & EV1 & T1 & N1 & _ & _ & _ & (PK & alloc & Ear)).
    eapply (GzLiftSeqP.gzl_seq raw_malloc raw_free PS gzst Bt ZHooksD.G0
              (fun hk => GzErrorS.gz_error_h hk g err msg) k d 1 1 n2 j2 (gz_blks g) _ own2 R2 st _ Q _ SW RL1 RL2 LF2).
    - destruct (cpre_blocks _ _ _ _ _ _ _ _ _ _ _ _ _ CPK) as (HLR & HND & HLT).
      destruct (cpre_alloc _ _ _ _ _ _ _ _ _ _ _ _ _ CPK) as (HAN & HAT).
       
      eapply (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free PS gzst ZHooksD.G0
                (fun hk => GzErrorS.gz_error_h hk g err msg) 1 d (gz_blks g) st _ _ ar gr esr E1).
      + cbn [ZHooksS.gs_log ZHooksS.gs0] in L1. rewrite app_nil_r in L1. exact L1.
      + cbn [ZHooksS.gs_tick ZHooksS.gs0] in EV1. exact EV1.
      + exact N1.
      + destruct IH as (NDg & _). apply NoDup_ListNoDup in NDg. exact NDg.
      + intros b Hb. destruct IH as (_ & INg & _). destruct (INg b Hb) as (kb & Lk & _).
        exact (GzKeepSeqP.lookup_some_in_k _ _ _ (LOOKUP _ _ _ _ HLR Lk)).
      + exact HND.
      + exact HLT.
      + exact HAN.
      + unfold GzOpenS.GZERROR_TICKS in HAT. lia.
      + eapply GzLiftSeqP.gzl_implM_leaves;
        [| exact (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free gzst ZHooksD.G0 _ d ar gr E1)].
      exact (HGERR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m st d LB LBL p g err msg lo B Ha0 Ha1 Herr HMSG HPO REP (in_heap_lbl _ _ _ _ IH) CPK).
    - intros a1r d1 st1 ms1 [[HPD (Ea & Esch & Ecfg & Ealloc & Esys & Eerr)] OLDK].
      cbn [fst snd] in Ea, Esch, Ecfg, OLDK. subst a1r.
       
      assert (ERR : -2^31 <= DslZlibS.zt_errno (DState.d_t d) < 2^31 -> -2^31 <= DslZlibS.zt_errno (DState.d_t d1) < 2^31).
      { intros HE. rewrite Eerr.
        destruct (gzerr_h_errno ZHooksD.G0 g err msg (ZHooksS.gs0 d) ar gr E1) as [X|X]; rewrite X;
          cbn [ZHooksS.gs_errno ZHooksS.gs0]; lia. }
      assert (ALC : DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + GzOpenS.GZERROR_TICKS).
      { destruct (cpre_alloc _ _ _ _ _ _ _ _ _ _ _ _ _ CPK) as (HAN & HAT).
        rewrite Ealloc, T1. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        unfold GzOpenS.GZERROR_TICKS in *.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
      assert (SYS : DslZlibS.zt_sys (DState.d_t d1) = DslZlibS.zt_sys (DState.d_t d)).
      { rewrite Esys. exact (gzerr_h_sys ZHooksD.G0 g err msg (ZHooksS.gs0 d) ar gr E1). }
       
      assert (FRESH : forall b, In b (gz_blks ar) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b).
      { intros b Hb. destruct (cpre_alloc _ _ _ _ _ _ _ _ _ _ _ _ _ CPK) as (HAN & HAT).
        cbn [ZHooksS.gs_tick ZHooksS.gs0] in EV1.
        apply (gzerr_kept_fresh esr (DState.d_alloc_n d) (gz_blks g) b HAN);
          [unfold GzOpenS.GZERROR_TICKS in HAT; lia| exact EV1|].
        exact (Permutation_in _ PK Hb). }
      destruct HPD as (F1 & fc1 & FRG & HPOST & HLK).
      destruct HPOST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1
                         & LBL1 & EMS & CP & BK & LK & REP1 & IH1).
      subst ms1. cbn [snd] in HLK.
      assert (FR1 : rw_cells PS m1 (q - fk) cs).
      { apply (GzErrNullP.keep_frame RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS GZ_RPRES_CLIENT
                 GZ_RCLIENT_ABOVE LB LBL sp tp _ lo m st1 d1 m1 LBL1 fc1 B (q - fk) cs CP HSP); [| exact FR].
        intros a Ha. rewrite FRS in Ha. apply HFX. lia. }
      exact (CONT ar d1 st1 m1 LBL1 F1 fc1 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
               (ex_intro _ alloc Ear) FRG CP BK LK HLK REP1 IH1 FR1 Esch Ecfg ALC SYS ERR OLDK FRESH).
  Qed.
End GzErrCallSeg.
