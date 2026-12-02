(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                           md5                                  *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                         md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_checkA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (5) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_checkA.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_checkA.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb e38fb926e2e81d4b4ef48f9e87e0964c *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZChecksum.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.AdlerModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LENGTH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_CHECK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_zriA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation bsegs := RtImageB.rtb_psegs.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure.

Definition PC_CHECK_J : Z := 0xa2fa4.
Definition PC_CHECK_T : Z := 0xa3580.
Definition PC_CHECK_P : Z := 0xa1afc.

Ltac ck_close_common RT AF X Σ m m1 MU WM XO HS HA intro_lemma frame_tac :=
  let SEPNI := fresh "SEPNI" in let SEPNO := fresh "SEPNO" in let XSEP := fresh "XSEP" in
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO];
  pose proof (xo_laysep _ XO) as XSEP;
  itr_groupsA MU WM;
  apply intro_lemma; ired;
  [ frame_tac
  | eapply isaved_munch; [eassumption| exact MU| exact WM
      | maW_cases; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _ |- _ => clear - XSt XLay XAs XNo; lia end
      | lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt; lia end]
  | let XFr := fresh "XFr" in let SRF := fresh "SRF" in let FSS := fresh "FSS" in let FSA := fresh "FSA" in let FSL := fresh "FSL" in let FRL := fresh "FRL" in
    let q := fresh "q" in let l := fresh "l" in let INq := fresh "INq" in let Q1 := fresh "Q" in let Q2 := fresh "Q" in let H1 := fresh "FS" in let H2 := fresh "FS" in
    pose proof (xo_fr _ XO) as XFr; unfold apart, sh_apart in XFr;
    pose proof (shad_range (ix_Fr X) ltac:(lia)) as SRF; unfold SHB, K_HIGH_SHADOW_hi in SRF;
    pose proof (ix_fr_apart RT AF X Σ m XO HS HA) as (FSS & FSA & FSL & FRL);
    destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & _); destruct (ix_fr_apart_out RT AF X Σ m XO HS HA q l INq) as [H1 H2];
    eapply ifake_munch; [eassumption| exact MU| exact WM|];
    maW_cases; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _ |- _ =>
      clear - XSt XLay XAs XNo XFr SRF FSS FSA Q1 Q2 H1 H2; lia end
  | eassumption
  | first [ lazymatch goal with ZS : rw_cells bsegs m1 (il_S (ix_L X)) _ |- _ =>
              do 5 eexists; unfold izs_call_cells, izs_priv_cells;
              cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr ii_errmsg ii_imsgs nth Z.to_nat Pos.to_nat Z.ltb Z.sub]; ired; rewrite ?wz_wrap64; close_cells ZS end
          | lazymatch goal with ZS : izs _ bsegs m1 (ix_L X) _ |- _ =>
              revert ZS; unfold izs, izs_call_cells, izs_priv_cells; ired; let Z' := fresh "ZS" in intros Z'; exact Z' end ]
  | constructor; ired; [ unfold isA, isA_cells; cbn [Z_irep.win_addr ZG_irep.cp_addr]; ired;
                        try (lazymatch goal with EWB : is_window_blk _ = Some _ |- _ => rewrite EWB; cbn [Z_irep.win_addr] end);
                        rewrite ?wz_wrap64; lazymatch goal with GA : rw_cells bsegs m1 (il_As (ix_L X)) _ |- _ => close_cells GA end; try apply Z_infl_c_pure.le4_swrap32
                      | first [ assumption | lazymatch goal with GT : rw_cells bsegs m1 (il_As (ix_L X) + 7160) _ |- _ => eexists; unfold isT_cells; ired; close_cells GT end ]
                      | assumption| assumption| assumption
                      | first [ assumption | unfold iwin; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end ]
                      | assumption
                      | first [ assumption | unfold ilay_okA in *; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end ] ]
  | assumption
  | assumption
  | unfold iout in *; first [ assumption | erewrite Z_infl_defs2.iout_bytes_ext; [eassumption| reflexivity] ]
  | assumption
  | lazymatch goal with CPA : agree_on (CP X) _ m |- _ =>
      apply (CP_agree RT AF X Σ (ix_m0 X) m m1 _ XO HS HA CPA MU);
      let x := fresh "x" in let R := fresh "R" in
      maW_cases3 x R;
      first [ left; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt R; lia end
            | right; unfold ix_W; cbn [outside]; let O1 := fresh "O" in let O2 := fresh "O" in let O3 := fresh "O" in
              intros (O1 & O2 & O3 & _); first [apply O1; clear - R; lia| apply O2; clear - R; lia| apply O3; clear - R; lia] ] end
  | assumption ].

Ltac ck_close_imemk RT AF m c :=
  lazymatch goal with |- IMEMK ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
  ck_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMK_intro
    ltac:(idtac; lazymatch goal with |- iframeK _ ?r' _ => lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) ?cs |- _ =>
          lazymatch cs with context [il_NI _ + ir_next ?rr] =>
          exists (irset_next r' (ir_next rr)); do 8 eexists; split; [ired; repeat split; reflexivity | unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM] end end end)
  end end.

Ltac ck_close_imem RT AF m c :=
  lazymatch goal with |- IMEM ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
  ck_close_common RT AF X Σ m m1 MU WM XO HS HA IMEM_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) _ |- _ => do 8 eexists; unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM end)
  end end.

Ltac ck_close_imeml RT AF m c :=
  lazymatch goal with |- IMEML ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
  ck_close_common RT AF X Σ m m1 MU WM XO HS HA IMEML_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) _ |- _ => do 10 eexists; unfold islots; cbv zeta; ired; close_cells FRM end)
  end end.

Section A_CHECK.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition CKQ (X : ictx) (r1 : iregs) (q : iscrh) : Prop :=
  h26 q = wz (il_NI (ix_L X) + ir_next r1) /\ h13 q = wz 5 /\ h22 q = wz (Z.shiftr (il_As (ix_L X) + 16) 3 + SHB)
  /\ h20 q = wz (ir_bits r1) /\ h19 q = wz (ir_have r1) /\ h23 q = wz (ir_hold r1) /\ h1 q = wz (ix_Fr X).

Definition CKT (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h26 q = wz (il_NI (ix_L X) + ir_next r) /\ h14 q = wz (il_As (ix_L X) + 28) /\ h15 q = wz (il_As (ix_L X) + 8)
  /\ h20 q = wz (ir_bits r) /\ h19 q = wz (ir_have r) /\ h23 q = wz (ir_hold r) /\ h1 q = wz (ix_Fr X).

Definition chk_ovA (s : inflate_state) (c : icall) (r : iregs) : option Z :=
  if chk_out r =? 0 then None
  else Some (UPDATE_CHECK_bytes s (is_check s) (arr_slice (ic_outbuf c) (ir_put r - chk_out r) (chk_out r))).

Definition ck_W (X : ictx) : list ivl :=
  [(ix_spb X - 176, ix_spb X + 568); (il_S (ix_L X), il_S (ix_L X) + 112); (il_As (ix_L X), il_As (ix_L X) + 168)].
Lemma ck_W_client : forall X Σ, ix_ok X -> IΣ RT X Σ -> wclient (ck_W X) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ XO (LV & FRS & SP0). pose proof (xo_stack _ XO) as XSt. pose proof (xo_state _ XO) as XAs. destruct (xo_sf _ XO) as (INf & F1 & F2). unfold ck_W.
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
  apply wclient_cons; [intros x Hx; right; right; right; left; exists (ix_sf X), (ix_sk X); rewrite FRS; unfold ix_frames; split; [right; exact INf| lia]|].
  apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (il_As (ix_L X)), ZI_SIZE. rewrite LV. split; [exact (proj2 (proj2 (proj2 XAs)))| lia].
Qed.

End A_CHECK.
