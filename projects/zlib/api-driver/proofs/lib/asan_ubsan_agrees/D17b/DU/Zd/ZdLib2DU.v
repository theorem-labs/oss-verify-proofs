(*              (Part D, the deflate top,           ): ZdStmt2DU.zd_lib2DU for the concrete srep_def / trep, the top's
   ZD2_U, as a DECOMPOSITION into four named premises:
   - DFACTS6x: ZdDeflTopU's per-call model facts at        's DeflInst6x.SAFEG6x (F0a's ZdDeflFacts0U.dfacts0_of gives
     them at gzhead 0 modulo MI / BSL / IBV and SAFE; F0b, FG, RDI open). It closes BOTH the deflate field
     (ZdDeflTopU.deflate_stmtU_of) and deflateParams' inner flush (ZdDeflBlockU.zd_block_of = ZdParamsU's ZD_BLOCK);
   - BS_ROOM_SD: strstart - block_start <= 2^61 on represented states (            's                ONE RDI conjunct
     for deflateSetDictionary's walk and ZdParamsU's BS_ROOM, which bs_room_of derives from it);
   - SETDICT (       's walk), COPY (unit-d's walk).
   The run instance is        's laid DeflInst6x.deflate_run6ug_U6 with ZdDeflGzU.deflate_core_g_null.
   Six fields close by wiring alone, as ZD_U's did (tune, getdict, reset, resetkeep, setheader, prime: ZdLiftU's r11
   lifts with ZdDeqSmallU / ZdDeqResetU and CkLibDU's checks).
   w-r3 (                        ): dfacts_stmt returns the twin the run uses (exists ds''), as ZdDeflTopU's DFACTS.
   w-r4 (the early-return split): the run is DRGU,        's instance (weakened to the deflate_run6uge form) or        's
   early returns (DeflEarly6u.deflate_run6uge_U6), at SAFEU = SAFEG6x \/ SAFEE; DFACTS6x is dfacts_stmt SAFEU, so an
   early call's discharge gives SAFEE and every other call's SAFEG6x.
   r5 (          , APPEND): zd_lib2DU_ok binds SETDICT (       's ZdSetDictU, with its two Section hypotheses
   BS_ROOM_SD and ADLER_SD) and COPY (unit-d's ZdCopyClosedU.copy_closed), so ZD2_U is left with three named premises:
   DFACTS6x, BS_ROOM_SD and ADLER_SD (the last two are ruled RDI conjuncts).
   r17 (          , the RDI text): deflate's field and deflateParams' inner flush take ZdRdiDeflU.rdi_deflate_ok and
   ZdRdiProjU.byx_U (ZdDeflTopU / ZdDeflBlockU's RDI_DEFL / BYXT); the lifts take RDIS and deflateParams' switch
   RDI_PSW, two new named premises (the posts' owners discharge them). deflateParams is applied argument-order-free.
   DC14 (                       , the "DC14 set";             's              ): zlib 1.4's ZdCopyClosedU.copy_closed
   takes three rows for the model's copy DeflPend.dcpy14 (DEQ_DC14_row, RDI_DC14_row, PH_DEQ_row: the first two carry
   DeflPend.PH as a named premise, the third is the flip's row); zd_lib2DU_ok takes them as three named premises. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Ck Require CkLibDU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflInst6x CalleeKits6u Defl6xApi DeflEarly6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmt2DU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdLiftU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqSmallU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeqResetU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdParamsU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflGzU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflTopU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflBlockU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRows14U.   (* DC14: the 1.4 reset / resetkeep / prime rows *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSetDictU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdCopyClosedU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiProjU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiSdStmtU.   (*        's           RDI_SETDICT, statement only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdParamsU ZdRdiProjU.   (* r17g: gsn_stmtU, byx_U *)
Open Scope Z_scope.

(** the run instance:        's DeflInst6x (all five strategies) at ROM6u *)
Definition DRG6x : forall fx : asan_ubsan_agrees.PropExec.FPState, @Defl6xApi.deflate_run6ug fx CalleeKits6u.ROM6u DeflInst6x.SAFEG6x :=
  fun fx => @DeflInst6x.deflate_run6ug_U6 fx ZdDeflGzU.deflate_core_g_null.

(** w-r4: a deflate_run6ug run is a deflate_run6uge run (two more premises), and two uge runs give one for either SAFE *)
Lemma ug_uge : forall (fx : asan_ubsan_agrees.PropExec.FPState) ROM S, @Defl6xApi.deflate_run6ug fx ROM S -> @DeflEarly6u.deflate_run6uge fx ROM S.
Proof.
  intros fx ROM S H mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN _ _ RET ZR RO HD HS R10 R11 R2 R1.
  exact (H mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN RET ZR RO HD HS R10 R11 R2 R1).
Qed.

Lemma uge_or : forall (fx : asan_ubsan_agrees.PropExec.FPState) ROM S1 S2,
  @DeflEarly6u.deflate_run6uge fx ROM S1 -> @DeflEarly6u.deflate_run6uge fx ROM S2 ->
  @DeflEarly6u.deflate_run6uge fx ROM (fun gzh ds f => S1 gzh ds f \/ S2 gzh ds f).
Proof.
  intros fx ROM S1 S2 H1 H2 mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD [HS|HS] R10 R11 R2 R1.
  - exact (H1 mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD HS R10 R11 R2 R1).
  - exact (H2 mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD HS R10 R11 R2 R1).
Qed.

(** the run's SAFE: the instance's (SAFEG6x) or one of deflate()'s three early returns (       's SAFEE) *)
Definition SAFEU (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop :=
  DeflInst6x.SAFEG6x gzh ds f \/ DeflEarly6u.SAFEE gzh ds f.

Definition DRGU : forall fx : asan_ubsan_agrees.PropExec.FPState, @DeflEarly6u.deflate_run6uge fx CalleeKits6u.ROM6u SAFEU :=
  fun fx => uge_or fx CalleeKits6u.ROM6u _ _ (ug_uge fx _ _ (DRG6x fx)) (@DeflEarly6u.deflate_run6uge_U6 fx).

(** ZdDeflTopU's DFACTS premise, word for word, at a given SAFEG *)
Definition dfacts_stmt (SAFEG : gz_header -> deflate_state -> Z -> Prop) : Prop :=
  forall (m : word -> option byte) (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlib.zt)
    (pv : Z) (z : zstrm) (ds ds' : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) (inb : list Z) (out_cap flush : Z),
  ZdRepU.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepU.srep_at m L HA pv z ds' S p gh -> ZtRepU.trep m t LA HA ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds (zlength inb) out_cap flush = false ->
  DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds ->
  (ds_gzhead ds <> 0 ->
     (forall l, gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
     /\ (forall l, gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
     /\ (forall l, gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l ->
           Z.land (gzh_extra_len (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds))) 65535 <= zlength l)) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepU.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopU.dfacts SAFEG (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds ds'' gh (mkZCall inb out_cap z) flush.

(** ZdParamsU's BS_ROOM from the one RDI conjunct BS_ROOM_SD: the twin's lookahead is below 2^31 (dsk_inv), and the
    twin has the model state's lookahead (DEQs) *)
Lemma bs_room_of : (forall (m : word -> option byte) L HA pv z ds, ZdRepU.srep_def m L HA pv z ds ->
                      ds_strstart ds - ds_block_start ds <= 2^61) ->
  forall (m : word -> option byte) L HA pv z ds, ZdRepU.srep_def m L HA pv z ds ->
    ds_strstart ds - ds_block_start ds + ds_lookahead ds < 2^63.
Proof.
  intros SD m L HA pv z ds SR. pose proof (SD m L HA pv z ds SR) as B.
  destruct SR as (ds' & DQ & (S & p & gh & SA) & _ & _ & _).
  destruct SA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
  destruct IV as (_ & _ & _ & _ & _ & _ & _ & LA & _).
  pose proof (ZdTwinU.DEQs_f ds ds' DQ) as F.
  do 21 (destruct F as (_ & F)). destruct F as (EL & _). lia.
Qed.

Section Lib2DU.
Context {rc : runConstT}.
Hypothesis DFACTS6x : dfacts_stmt SAFEU.
Hypothesis BS_ROOM_SD : forall (m : word -> option byte) L HA pv z ds, ZdRepU.srep_def m L HA pv z ds ->
  ds_strstart ds - ds_block_start ds <= 2^61.
Hypothesis SETDICT : ZdStmt2DU.deflateSetDictionary_stmtU ZdRepU.srep_def.
Hypothesis COPY : @ZdStmt2DU.deflateCopy_stmtU rc ZdRepU.srep_def.
(** r17 (the RDI text): the posts' rows (ZdLiftU's lifts) and deflateParams' switch row (ZdParamsU's rider) *)
Hypothesis RDIS : ZdRdiStmtU.rdi_apisU.
Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.
Hypothesis GSN_PU : ZdParamsU.gsn_stmtU.   (* r17g: the guard's fact (       's ZdParams rider) *)

(* DC14 (            ): field by field. A failing `exact` of a 1.3.1 model row (deflateReset_m) against ZdLiftU's 1.4
   row (Api14.deflateReset14_m) unfolds both model functions: the old field-blind `first` ran past the 900 s cap. The
   reset / resetkeep / prime rows are ZdRows14U's (the 1.4 rows; the three lines s2's twin holds). *)
Local Ltac lift_side row :=
  first [ exact row | exact RDIS
        | intros F fc; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Ck.CkLibDU.ck_libDU_all _) ].

Theorem zd_lib2DU_of : @ZdStmt2DU.zd_lib2DU rc ZdRepU.srep_def ZtRepU.trep.
Proof.
  constructor.
  - exact (ZdDeflTopU.deflate_stmtU_of SAFEU DRGU DFACTS6x ZdRdiDeflU.rdi_deflate_ok ZdRdiProjU.byx_U).
  - eapply (ZdParamsU.deflateParams_stmtU_ok ZtRepU.trep);
      first [ exact (ZdDeflBlockU.zd_block_of SAFEU DRGU DFACTS6x ZdRdiDeflU.rdi_deflate_ok ZdRdiProjU.byx_U)
            | exact (bs_room_of BS_ROOM_SD) | exact RDI_PSW | exact GSN_PU | exact ZdRdiProjU.byx_U ].
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdLiftU.deflateTune_stmtU_r11;
      lift_side OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqSmallU.deq_tune_ok.
  - exact SETDICT.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdLiftU.deflateGetDictionary_stmtU_r11;
      lift_side OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqSmallU.deq_getdict_ok.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdLiftU.deflateReset_stmtU_r11;
      lift_side OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRows14U.deq_reset14_ok.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdLiftU.deflateResetKeep_stmtU_r11;
      lift_side OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRows14U.deq_resetkeep14_ok.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdLiftU.deflateSetHeader_stmtU_r11;
      lift_side OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqSmallU.deq_setheader_ok.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdLiftU.deflatePrime_stmtU_r11;
      lift_side OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRows14U.deq_prime14_ok.
  - exact COPY.
Qed.
End Lib2DU.

(** r5: SETDICT and COPY bound; the top's ZD2_U from DFACTS6x and the two RDI conjuncts. r17: the RDI rows *)
Section Lib2DUok.
Context {rc : runConstT}.
Hypothesis DFACTS6x : dfacts_stmt SAFEU.
Hypothesis BS_ROOM_SD : forall (m : word -> option byte) L HA pv z ds, ZdRepU.srep_def m L HA pv z ds ->
  ds_strstart ds - ds_block_start ds <= 2^61.
Hypothesis ADLER_SD : forall (m : word -> option byte) L HA pv z ds, ZdRepU.srep_def m L HA pv z ds ->
  ds_wrap ds = 1 -> AdlerModel.adler_canon (zs_adler z).
Hypothesis RDIS : ZdRdiStmtU.rdi_apisU.
Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.
Hypothesis GSN_PU : ZdParamsU.gsn_stmtU.   (* r17g: the guard's fact (       's ZdParams rider) *)
Hypothesis RDI_SD : ZdRdiSdStmtU.RDI_SETDICT.   (*        's           ZdSetDictU / P's post keeps RDI *)
Hypothesis DEQ_DC14 : ZdCopyClosedU.DEQ_DC14_row.   (* DC14: copy_closed's three rows (zlib 1.4) *)
Hypothesis RDI_DC14 : ZdCopyClosedU.RDI_DC14_row.
Hypothesis PH_DEQ : ZdCopyClosedU.PH_DEQ_row.

Theorem zd_lib2DU_ok : @ZdStmt2DU.zd_lib2DU rc ZdRepU.srep_def ZtRepU.trep.
Proof.
  eapply zd_lib2DU_of;
    first [ exact DFACTS6x | exact BS_ROOM_SD | exact (ZdSetDictU.deflateSetDictionary_stmtU_ok BS_ROOM_SD ADLER_SD RDI_SD)
          | exact (ZdCopyClosedU.copy_closed rc DEQ_DC14 RDI_DC14 PH_DEQ) | exact RDIS | exact RDI_PSW | exact GSN_PU
          | exact ZdRdiProjU.byx_U ].
Qed.
End Lib2DUok.
