(*              (Part D, ZD2_P,           ): ZdStmt2DP.zd_lib2DP for the concrete srep_def / trep, the top's ZD2_P, the
   P twin of               , as a DECOMPOSITION into three named premises:
   - DFACTS6xp: ZdDeflTopP's per-call model facts at SAFEP. It closes BOTH the deflate field
     (ZdDeflTopP.deflate_stmtP_of) and deflateParams' inner flush (ZdDeflBlockP.zd_block_ofP = ZdParamsP's ZD_BLOCK);
     ZdDeflSplitP.dfacts_g0P gives it at gzhead 0 modulo the same carve-outs as U's;
   - SETDICT (       's walk), COPY (unit-d's ZdCopyClosedP.copy_closedP, dcopy-p-r1).
   The run is DRGP: the P instance at every strategy (ZdDeflInstP.deflate_run6pg_PB, FB6 slots, with
   ZdDeflGzU.deflate_core_g_null), weakened to the deflate_run6pge form, or        's early returns
   (DeflEarly6p.deflate_run6pge_P6), at SAFEP = SAFEG6pB \/ SAFEE. P's deflateParams has no BS_ROOM premise.
   Six fields close by wiring alone (tune, getdict, reset, resetkeep, setheader, prime:        's ZdLiftP r11 lifts
   with ZdDeqSmallU / ZdDeqResetP and mmap-port's CkLibP.ck_libP). NEW.
   r2 (          , appended): zd_lib2DP_ok binds COPY (unit-d's ZdCopyClosedP.copy_closedP), so ZD2_P is left with
   DFACTS6xp and SETDICT (       's P twin, to come).
   r3 (          , appended): zd_lib2DP_ok2 also binds SETDICT (       's ZdSetDictP,       , with its Section
   hypothesis ADLER_SD, a ruled RDI conjunct; P has no BS_ROOM_SD), so ZD2_P is left with DFACTS6xp and ADLER_SD.
   r17 (          , the RDI text): as ZdLib2DU r17 (rdi_deflate_ok / byx_P into deflate and the inner flush; RDIS and
   RDI_PSW premises).
   DC14-P (                  , the plain twin of             's "DC14 set";             's              ): zlib 1.4's
   ZdCopyClosedP.copy_closedP takes three rows for the model's copy DeflPend.dcpy14 (DEQ_DC14_row, RDI_DC14_row,
   PH_DEQ_row: image free, U's word for word); zd_lib*DP_ok take them as three named premises. The reset /
   resetkeep / prime rows are the 1.4 ones (deq_*14_okP below, the P twins of ZdRows14U.deq_*14_ok), and
   zd_lib*DP_of is written field by field: a failing `exact` of a 1.3.1 row against ZdLiftP's 1.4 row unfolds
   both model functions (            's finding on U). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck Require CkLibP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require CalleeKits6p Defl6xApip DeflEarly6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqSmallU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflGzU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DP.Zd *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdLiftP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdParamsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdDeflTopP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdDeflBlockP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSafe0bP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdDeflInstP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdDeqResetP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdCopyClosedP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSetDictP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRdiProjP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require TreeModel Api14 Deflate.   (* DC14-P: the 1.4 rows *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRows14U.   (* DC14-P: the 1.4 rows' model-level cores *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiSdStmtU.   (*        's           RDI_SETDICT, statement only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdParamsP ZdRdiProjP.   (* r17g: gsn_stmtP, byx_P *)
Open Scope Z_scope.

(** the run instance: every strategy at ROM6p, the block functions' SAFE at FB6 *)
Definition DRG6pB : forall fx : asan_ubsan_agrees.PropExec.FPState, @Defl6xApip.deflate_run6pg fx CalleeKits6p.ROM6p ZdSafe0bP.SAFEG6pB :=
  fun fx => @ZdDeflInstP.deflate_run6pg_PB fx ZdDeflGzU.deflate_core_g_null.

(** a deflate_run6pg run is a deflate_run6pge run (two more premises), and two pge runs give one for either SAFE *)
Lemma pg_pge : forall (fx : asan_ubsan_agrees.PropExec.FPState) ROM S, @Defl6xApip.deflate_run6pg fx ROM S -> @DeflEarly6p.deflate_run6pge fx ROM S.
Proof.
  intros fx ROM S H mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN _ _ RET ZR RO HD HS R10 R11 R2 R1.
  exact (H mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN RET ZR RO HD HS R10 R11 R2 R1).
Qed.

Lemma pge_or : forall (fx : asan_ubsan_agrees.PropExec.FPState) ROM S1 S2,
  @DeflEarly6p.deflate_run6pge fx ROM S1 -> @DeflEarly6p.deflate_run6pge fx ROM S2 ->
  @DeflEarly6p.deflate_run6pge fx ROM (fun gzh ds f => S1 gzh ds f \/ S2 gzh ds f).
Proof.
  intros fx ROM S1 S2 H1 H2 mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD [HS|HS] R10 R11 R2 R1.
  - exact (H1 mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD HS R10 R11 R2 R1).
  - exact (H2 mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD HS R10 R11 R2 R1).
Qed.

(** the run's SAFE: the instance's (SAFEG6pB) or one of deflate()'s three early returns (       's SAFEE) *)
Definition SAFEP (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop :=
  ZdSafe0bP.SAFEG6pB gzh ds f \/ DeflEarly6p.SAFEE gzh ds f.

Definition DRGP : forall fx : asan_ubsan_agrees.PropExec.FPState, @DeflEarly6p.deflate_run6pge fx CalleeKits6p.ROM6p SAFEP :=
  fun fx => pge_or fx CalleeKits6p.ROM6p _ _ (pg_pge fx _ _ (DRG6pB fx)) (@DeflEarly6p.deflate_run6pge_P6 fx).

(** ZdDeflTopP's DFACTS premise, word for word, at a given SAFEG *)
Definition dfacts_stmtP (SAFEG : gz_header -> deflate_state -> Z -> Prop) : Prop :=
  forall (m : word -> option byte) (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlib.zt)
    (pv : Z) (z : zstrm) (ds ds' : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) (inb : list Z) (out_cap flush : Z),
  ZdRepP.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepP.srep_at m L HA pv z ds' S p gh -> ZtRepP.trep m t LA HA ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds (zlength inb) out_cap flush = false ->
  DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds ->
  (ds_gzhead ds <> 0 ->
     (forall l, gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
     /\ (forall l, gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
     /\ (forall l, gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l ->
           Z.land (gzh_extra_len (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds))) 65535 <= zlength l)) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepP.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopP.dfacts SAFEG (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds ds'' gh (mkZCall inb out_cap z) flush.

(** zlib 1.4 (       , DC14-P): ZdLiftP's 1.4 rows DEQ_RESET / DEQ_RESETKEEP / DEQ_PRIME on P, the P twins of
    ZdRows14U.deq_*14_ok: ZdRows14U's model-level cores, the twin's shape facts from ZdDeqResetP.shape_twinP (as
    ZdDeqResetP does for the 1.3.1 rows) *)
Theorem deq_reset14_okP : forall ds1 ds2 zc,
  ZdRepP.dsizesP ds2 -> TreeModel.tree_lens ds2 -> (exists S p, ZdRepP.dsk_inv ds2 S p) -> ZdDeqU.DEQs ds1 ds2 ->
  snd (Api14.deflateReset14_m ds1 zc) = snd (Api14.deflateReset14_m ds2 zc)
  /\ ZdDeqU.DEQs (fst (Api14.deflateReset14_m ds1 zc)) (fst (Api14.deflateReset14_m ds2 zc)).
Proof.
  intros ds1 ds2 zc SZ TL IV DQ.
  destruct (ZdDeqResetP.shape_twinP ds1 ds2 (proj1 DQ) SZ TL IV) as (Lh & _ & _ & _ & _ & L1 & L2 & L3 & Hw & _).
  exact (ZdRows14U.deq_reset14_core ds1 ds2 zc DQ Lh L1 L2 L3 Hw).
Qed.

Theorem deq_resetkeep14_okP : forall ds1 ds2 zc,
  ZdRepP.dsizesP ds2 -> TreeModel.tree_lens ds2 -> (exists S p, ZdRepP.dsk_inv ds2 S p) ->
  ZdHzNewU.KEEP_NOBUF ds1 -> ZdDeqU.DEQs ds1 ds2 ->
  snd (Api14.deflateResetKeep14_m ds1 zc) = snd (Api14.deflateResetKeep14_m ds2 zc)
  /\ ZdDeqU.DEQs (fst (Api14.deflateResetKeep14_m ds1 zc)) (fst (Api14.deflateResetKeep14_m ds2 zc)).
Proof.
  intros ds1 ds2 zc SZ TL IV NOBUF DQ.
  destruct (ZdDeqResetP.shape_twinP ds1 ds2 (proj1 DQ) SZ TL IV) as (_ & _ & _ & _ & (SS0 & _) & L1 & L2 & L3 & _ & _).
  exact (ZdRows14U.deq_resetkeep14_core ds1 ds2 zc DQ L1 L2 L3 SS0 NOBUF).
Qed.

Theorem deq_prime14_okP : forall ds1 ds2 bits value,
  (Deflate.deflateStateCheck ds1 = false -> ds_pending ds1 = 0) ->
  ZdRepP.dsizesP ds2 -> TreeModel.tree_lens ds2 -> (exists S p, ZdRepP.dsk_inv ds2 S p) -> ZdDeqU.DEQs ds1 ds2 ->
  snd (Api14.deflatePrime14_m ds1 bits value) = snd (Api14.deflatePrime14_m ds2 bits value)
  /\ ZdDeqU.DEQs (fst (Api14.deflatePrime14_m ds1 bits value)) (fst (Api14.deflatePrime14_m ds2 bits value)).
Proof.
  intros ds1 ds2 bits value G SZ TL IV DQ.
  destruct (ZdDeqResetP.shape_twinP ds1 ds2 (proj1 DQ) SZ TL IV) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Rm).
  exact (ZdRows14U.deq_prime14_core ds1 ds2 bits value G DQ Rm).
Qed.

Section Lib2DP.
Context {rc : runConstT}.
Hypothesis DFACTS6xp : dfacts_stmtP SAFEP.
Hypothesis SETDICT : ZdStmt2DP.deflateSetDictionary_stmtP ZdRepP.srep_def.
Hypothesis COPY : @ZdStmt2DP.deflateCopy_stmtP rc ZdRepP.srep_def.
(** r17 (the RDI text): the posts' rows (ZdLiftP's lifts) and deflateParams' switch row (ZdParamsP's rider) *)
Hypothesis RDIS : ZdRdiStmtU.rdi_apisU.
Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.
Hypothesis GSN_PP : ZdParamsP.gsn_stmtP.   (* r17g: the guard's fact (       's ZdParams rider) *)

(** DC14-P: the six lifts' side goals (the row, the RDI rows, the checksum library), one field at a time *)
Local Ltac lift_sideP row :=
  first [ exact row | exact RDIS
        | intros F fc; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck.CkLibP.ck_libP (fx := asan_ubsan_agrees.PropExec.mkFP F fc))
        | idtac ].

Theorem zd_lib2DP_of : @ZdStmt2DP.zd_lib2DP rc ZdRepP.srep_def ZtRepP.trep.
Proof.
  constructor.
  - exact (ZdDeflTopP.deflate_stmtP_of SAFEP DRGP DFACTS6xp ZdRdiDeflU.rdi_deflate_ok ZdRdiProjP.byx_P).
  - eapply (ZdParamsP.deflateParams_stmtP_ok ZtRepP.trep);
      first [ exact (ZdDeflBlockP.zd_block_ofP SAFEP DRGP DFACTS6xp ZdRdiDeflU.rdi_deflate_ok ZdRdiProjP.byx_P)
            | exact RDI_PSW | exact GSN_PP | exact ZdRdiProjP.byx_P ].
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLiftP.deflateTune_stmtP_r11; lift_sideP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqSmallU.deq_tune_ok.
  - exact SETDICT.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLiftP.deflateGetDictionary_stmtP_r11; lift_sideP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqSmallU.deq_getdict_ok.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLiftP.deflateReset_stmtP_r11; lift_sideP deq_reset14_okP.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLiftP.deflateResetKeep_stmtP_r11; lift_sideP deq_resetkeep14_okP.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLiftP.deflateSetHeader_stmtP_r11; lift_sideP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqSmallU.deq_setheader_ok.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLiftP.deflatePrime_stmtP_r11; lift_sideP deq_prime14_okP.
  - exact COPY.
Qed.
End Lib2DP.

(** r2: COPY bound; the top's ZD2_P from DFACTS6xp and SETDICT. r17: the RDI rows *)
Section Lib2DPok.
Context {rc : runConstT}.
Hypothesis DFACTS6xp : dfacts_stmtP SAFEP.
Hypothesis SETDICT : ZdStmt2DP.deflateSetDictionary_stmtP ZdRepP.srep_def.
Hypothesis RDIS : ZdRdiStmtU.rdi_apisU.
Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.
Hypothesis GSN_PP : ZdParamsP.gsn_stmtP.   (* r17g: the guard's fact (       's ZdParams rider) *)
Hypothesis DEQ_DC14 : ZdCopyClosedP.DEQ_DC14_row.   (* DC14-P: copy_closedP's three rows (zlib 1.4) *)
Hypothesis RDI_DC14 : ZdCopyClosedP.RDI_DC14_row.
Hypothesis PH_DEQ : ZdCopyClosedP.PH_DEQ_row.

Theorem zd_lib2DP_ok : @ZdStmt2DP.zd_lib2DP rc ZdRepP.srep_def ZtRepP.trep.
Proof.
  eapply zd_lib2DP_of;
    first [ exact DFACTS6xp | exact SETDICT | exact (ZdCopyClosedP.copy_closedP rc DEQ_DC14 RDI_DC14 PH_DEQ) | exact RDIS | exact RDI_PSW | exact GSN_PP | exact ZdRdiProjP.byx_P ].
Qed.
End Lib2DPok.

(** r3: SETDICT bound as well; the top's ZD2_P from DFACTS6xp and the RDI conjunct ADLER_SD. r17: the RDI rows *)
Section Lib2DPok2.
Context {rc : runConstT}.
Hypothesis DFACTS6xp : dfacts_stmtP SAFEP.
Hypothesis ADLER_SD : forall (m : word -> option byte) L HA pv z ds, ZdRepP.srep_def m L HA pv z ds ->
  ds_wrap ds = 1 -> AdlerModel.adler_canon (zs_adler z).
Hypothesis RDIS : ZdRdiStmtU.rdi_apisU.
Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.
Hypothesis GSN_PP : ZdParamsP.gsn_stmtP.   (* r17g: the guard's fact (       's ZdParams rider) *)
Hypothesis RDI_SD : ZdRdiSdStmtU.RDI_SETDICT.   (*        's           ZdSetDictU / P's post keeps RDI *)
Hypothesis DEQ_DC14 : ZdCopyClosedP.DEQ_DC14_row.   (* DC14-P: copy_closedP's three rows (zlib 1.4) *)
Hypothesis RDI_DC14 : ZdCopyClosedP.RDI_DC14_row.
Hypothesis PH_DEQ : ZdCopyClosedP.PH_DEQ_row.

Theorem zd_lib2DP_ok2 : @ZdStmt2DP.zd_lib2DP rc ZdRepP.srep_def ZtRepP.trep.
Proof.
  eapply zd_lib2DP_ok;
    first [ exact DFACTS6xp | exact (ZdSetDictP.deflateSetDictionary_stmtP_ok ADLER_SD RDI_SD) | exact RDIS | exact RDI_PSW | exact GSN_PP | exact ZdRdiProjP.byx_P
          | exact DEQ_DC14 | exact RDI_DC14 | exact PH_DEQ ].
Qed.
End Lib2DPok2.
