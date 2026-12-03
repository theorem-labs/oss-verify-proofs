(*                         (                   ;            's re-scope       , mapping       ): STATEMENT HEADER of the AU
   serializer kinds, the AU twin of      's                            (             ) at the r2 ASan+UBSan dsl_serialize
   (dsl.c         ). Statements only. Tree path D17b/DUAU/Tr2/Sp/SerKindsA.v. Statements     OK (           ).
   EDITION r5 (                 ; SUPERSEDES r4         ;                    on                           ,            's
   sheet                           6cb3c42d item 4): TWO premises more, nothing else. dsl_ser_str (both K heads,
   A_serZsA zs_iA / zs_dA) runs strlen, an ASan interceptor, on strm->msg's text, so the bodies take kstrA, whose
   strlen_okA needs the text's shadow and window; with glob_shzA free no other premise gives them.
   - ser_inf_A_stmt, after GS_SERWIN: MSGS : MsgsTopA.msgs_lawA glob_shzA (         's law word for word; at the
     composition's glob_shzA it is MsgsTopTopA.msgs_topA,         ).
   - ser_def_A_stmt, after GS_SERWIN: ERRMSGS : ErrMsgsA.errmsgs_lawA glob_shzA (NEW law text Sp/ErrMsgsA.v, the z_errmsg
     twin of MsgsTopA; at the composition's glob_shzA it is ErrMsgsTopA.errmsgs_topA).
   Dependents rebuilt in the same round (   ): A_serRefA, A_serNoneA, A_serRawA.
   EDITION r4 (                 ;                          ): r3          never placed; no dependents
   (                           ). ONE premise more on ser_inf_A_stmt / ser_def_A_stmt, nothing else.
   GS_SERWIN : forall m, glob_shzA m -> ShadowA.shz psegs m AddrAU.d_ser_win 32768. dsl_ser_bytes (S, ser_win, len)
   after Get*Dictionary checks ser_win's shadow, and with glob_shzA free no other premise gives it
   (                             ;                    (A);                    names it GS_SERWIN). At the composition's
   glob_shzA it is Sp/GlobRowsTopA.ser_win_shzTopA (the AU relabel of           's ASan GlobRowsTopA         , whose GS_SW
   is this premise word for word;                   ): GlobShzA.glob_okA at the row (d_ser_win, 32768).
   Each type IS the arm_machA field's type at the instance (ASpMachI4's SD / SI / SR / SZ / SN / SF), nothing stronger:
   ArmStmtA.ser_stmtA / ser_none_stmtA / ser_refuse_stmtA <librep> <hp> AI glob_shzA ...
   - K_RAW / K_ZBUF / none: generic in librep / hp (as U's raw / zbuf), premises = the library law record LibRepA.lib_lawsA
     librep hp (= arm_machA's lr_* fields word for word; at the instance LibRepAP.LIB_LAWS_A_ok gives it from rep_lawsA).
   - K_INF / K_DEF: at the instance LIB := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA,
     hp := LibRepA.hpA (RA-1), with the representation laws REPL : LibRepA.rep_lawsA .. (as ASpMachI4) and the placed AU zlib
     CONTRACT statements as premises (                  ): Zi/ZiPureStmtA.inflateMark_stmtA, Zi/A_igdwStmtGD.inflateGetDictionary_stmtA2;
     Zd/ZdStmt2A.deflatePending_stmtA, Zd/A_dbStmt.deflateBound_stmtA, Zd/ZdStmt2GDA.deflateGetDictionary_stmtA2 (r3,         the
     ADDITIVE sibling editions,             /                     dp / lp may lie in dsl.c's statics band [d_fa_n, d_environ),
     where ser_win is (DslcBandA.ser_win_in_dslcA); the r2 editions' img_hi <= dp cannot hold at dp = ser_win,
                            ). No SREP_*_ZS /
     srep_def_rdi premise (U's v2): the AU representations CONTAIN them (ZiRepA.srep_infA / ZdRepA.srep_defA have ZRepA.zsrepA
     as a conjunct; srep_defA has ZdRdiDefU.dsk_rdi LAST); the fields' zero shadow comes from the stream's live arena block
     (A_serKeptA.ser_heap_shzA).
   - every kind: LAWS : Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA (SerFrameA's close: GS_FRAME, ACI_FILE / ACI_BUF), and
     HSM1 : D6A.FrameOccA.stack_malloc_occ6a (AHEAP AI) 1 (           ENT always takes the class-1 fake frame at +0x78);
     r2 (      ): HSM0 : .. 0 (dsl_ser_u32 / dsl_ser_str's class-0 fake frames) and FREL : D6A.FrameA.fake_release_a (AHEAP AI)
     (their release and TAIL's), as the call layer's Section hypotheses; FFLAG is LAWS's al_fake_flag.
   - the streams: ASpMach.ser_inf_streamfA / ser_def_streamfA at zser_inf := ZArmsModel.ZSI, zser_def := ZArmsModel.ZSD
     (                         ; ZSerPub.ser_inf_pub / ser_def_pub), ser_bytes_streamfA for K_RAW / K_ZBUF.
   - K_DEF's refuse (am_ser_refuseA): no premise beyond the instance: a K_DEF slot's srep_defA carries dsk_rdi, which
     excludes dslp_win13 (the r2 code has no window check). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState DslMonad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdStmt2A A_dbStmt ZdStmt2GDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA ZiPureStmtA A_igdwStmtGD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA ASpMach.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU DAUImg.   (* r4: GS_SERWIN's names *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require MsgsTopA ErrMsgsA.   (* r5: MSGS / ERRMSGS *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.

Section SerKindsA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.

  (** the premises every kind takes: the ASan layer's laws and the class-1 fake frame's allocator *)
  Definition ser_envA : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) 1
    (* r2 (      ): the call layer's runtime laws: dsl_ser_u32 / dsl_ser_str take a class-0 fake frame (A_serU32AW,
       A_serStrAW, A_serCallA: HSM0), and every fake frame's release (those and TAIL's ser_relA: FREL) *)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) 0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** K_RAW / K_ZBUF: generic (one dsl_ser_bytes of the slot's bytes) *)
  Definition ser_raw_A_stmt : Prop :=
    forall (librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) (hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lib_lawsA librep hp -> ser_envA ->
      ser_stmtA librep hp AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_RAW OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_bytes_streamfA.
  Definition ser_zbuf_A_stmt : Prop :=
    forall (librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) (hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lib_lawsA librep hp -> ser_envA ->
      ser_stmtA librep hp AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_ZBUF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_bytes_streamfA.
  (** a live slot without a payload (dsl.c's default case: a0 := 1): generic *)
  Definition ser_none_A_stmt : Prop :=
    forall (librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) (hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lib_lawsA librep hp -> ser_envA ->
      ser_none_stmtA librep hp AI glob_shzA.

  (** K_INF / K_DEF at the instance, with the AU zlib contracts *)
  Definition ser_inf_A_stmt : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.rep_lawsA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA ->
    ser_envA ->
    (* r4 GS_SERWIN *)
    (forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win 32768) ->
    (* r5 MSGS *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.MsgsTopA.msgs_lawA glob_shzA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiPureStmtA.inflateMark_stmtA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_igdwStmtGD.inflateGetDictionary_stmtA2 ->
    ser_stmtA LIB HPA AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_INF
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_inf_streamfA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSI).
  Definition ser_def_A_stmt : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.rep_lawsA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA ->
    ser_envA ->
    (* r4 GS_SERWIN *)
    (forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win 32768) ->
    (* r5 ERRMSGS *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ErrMsgsA.errmsgs_lawA glob_shzA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.deflatePending_stmtA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dbStmt.deflateBound_stmtA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2GDA.deflateGetDictionary_stmtA2 ->
    ser_stmtA LIB HPA AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_def_streamfA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSD).
  (** K_DEF with dslp_win13 (patch 13's refuse): at the instance, with NO further premise: the refusal is unreachable. The
      K_DEF slot (ZO_def z ds) is represented by ZdRepA.srep_defA (through MemInvAc's librep at LIB), whose LAST conjunct is
      ZdRdiDefU.dsk_rdi ds z (ZdRepA l.178); dsk_rdi contains DeflateDeqLz.HWI ds, whose first clause is
      ds_strstart ds + ds_lookahead ds <= ds_high_water ds; DslZlibD.dslp_win13 ds is high_water <? strstart + lookahead,
      so it is false, against the statement's premise dslp_win13 ds = true. A theorem about the representation: no
      hypothesis (                  ). *)
  Definition ser_refuse_A_stmt : Prop :=
    ser_refuse_stmtA LIB HPA AI glob_shzA exit_kitA.
End SerKindsA.
