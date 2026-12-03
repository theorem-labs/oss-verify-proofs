(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                            md5                                  *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                          md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_checkA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_checkA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_checkA.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta aae53b6d4b973df3e9b8953149669f7d *)
(* [comment removed for export] *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_checkA.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_checkA.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 3d1d47d40c0bf20af477a4174ca3e04b *)
(* [comment removed for export] *)
(* [P4        ]                    's P4 merge (w9, 1 diff3 block) finished at RT-both over base-b2 (         
                     s2): the merge block takes the both side; every branch on a state-loaded word (wrap, flags) is
   resolved by hand (remember + ck_bnz_true / a range lemma), since zs does not return on it; the raw path and the
   gzip middle / tail are re-walked at the RT-both PCs (crc32 via CrcB_wrap.crc32_specB_iface, LENGTH's gzip trailer
   via OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_lengthA.lengthB_gzh). arm_CHECK_okG's statement unchanged. *)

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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_pure.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zg_adler32_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_pureA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzCrcA.CrcB_wrap.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_lengthA.
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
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
(* [N6a] a W5N text in the load closure may set this zify flag to false globally (ZL2C's crc32 walk does); c14's
   proofs here were built with it true *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure.
Local Notation pullr := RefInflateArmLib.pullr.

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
    pose proof (xo_fr _ XO) as XFr; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart, sh_apart in XFr;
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
          exists (irset_next r' (ir_next rr)); do 7 eexists; split; [ired; repeat split; reflexivity | unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM] end end end)
  end end.

Ltac ck_close_imem RT AF m c :=
  lazymatch goal with |- IMEM ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
  ck_close_common RT AF X Σ m m1 MU WM XO HS HA IMEM_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) _ |- _ => do 7 eexists; unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM end)
  end end.

Ltac ck_close_imeml RT AF m c :=
  lazymatch goal with |- IMEML ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
  ck_close_common RT AF X Σ m m1 MU WM XO HS HA IMEML_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) _ |- _ => do 10 eexists; unfold islots; cbv zeta; ired; close_cells FRM end)
  end end.

(* [P4        ] zs at RT-both does not return on a branch over a register that holds a state word loaded from memory
   (wz (is_wrap s), wz (is_flags s)): its lia runs over the whole context. The word is `remember`ed before the branch's
   zs, so zs leaves `if negb (bv_eqb v (wz 0)) ..` pending; this resolves it from the value's range R, in a cleared
   context. (Zg_infl_a_lengthA's bnz_true is local to its Section.) *)
Ltac ck_bnz_true v Ev R :=
  let K := fresh "K" in
  assert (K : bv_eqb v (wz 0) = false)
    by (clear - Ev R; subst v; apply Bool.not_true_is_false; intro K; apply bv_eqb_eq in K; apply (f_equal bv_unsigned) in K;
        rewrite !unsigned_lit in K by lia; lia);
  rewrite K; cbn [negb]; clear K.

Section A_CHECK.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis ADLER32 : adler32_specA.

Definition CKQ (X : ictx) (wr : Z) (r1 : iregs) (q : iscrh) : Prop :=   (* [N6a] wr = is_wrap s *)
  h26 q = wz (il_NI (ix_L X) + ir_next r1) /\ h13 q = wz wr /\ h22 q = wz (Z.shiftr (il_As (ix_L X) + 16) 3 + SHB)
  /\ h25 q = wz (ir_bits r1) /\ h20 q = wz (ir_have r1) /\ h23 q = wz (ir_hold r1) /\ h1 q = wz (ix_Fr X).   (* [pc-inflate 1.4 B v2] at CHECK_J (       ) the loop exit leaves have in s4 = h20 and bits in s9 = h25, as CKL *)

Definition CKT (X : ictx) (r : iregs) (q : iscrh) : Prop :=   (* [pc-inflate 1.4 B v5] at CHECK_T (       ) 1.4 holds the slot-448 pointer As+28 in a3 = h13 (1.3.1 a4: regmap        ..        a4 -> a3), have in s4 = h20, bits in s9 = h25 *)
  h26 q = wz (il_NI (ix_L X) + ir_next r) /\ h13 q = wz (il_As (ix_L X) + 28) /\ h15 q = wz (il_As (ix_L X) + 8)
  /\ h25 q = wz (ir_bits r) /\ h20 q = wz (ir_have r) /\ h23 q = wz (ir_hold r) /\ h1 q = wz (ix_Fr X).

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

(* [N6a] the gzip middle's footprint: crc32's post munches the whole stack below inflate's sp, [lo, sp), so the stack
   part reaches down to lo *)
Definition ck_Wz (X : ictx) : list ivl :=
  [(ix_lo X, ix_spb X + 536); (il_S (ix_L X), il_S (ix_L X) + 112); (il_As (ix_L X), il_As (ix_L X) + 168)].
Lemma ck_Wz_client : forall X Σ, ix_ok X -> IΣ RT X Σ -> wclient (ck_Wz X) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ XO (LV & FRS & SP0). pose proof (xo_stack _ XO) as XSt. pose proof (xo_state _ XO) as XAs. destruct (xo_sf _ XO) as (INf & F1 & F2). unfold ck_Wz.
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
  apply wclient_cons; [intros x Hx; right; right; right; left; exists (ix_sf X), (ix_sk X); rewrite FRS; unfold ix_frames; split; [right; exact INf| lia]|].
  apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (il_As (ix_L X)), ZI_SIZE. rewrite LV. split; [exact (proj2 (proj2 (proj2 XAs)))| lia].
Qed.

Definition PC_CHECK_L : Z := 0xa1ad0.

Definition CKL (X : ictx) (wr : Z) (r0 r : iregs) (q : iscrh) : Prop :=   (* [P4        ] wr = is_wrap s, as CKQ *)
  h1 q = wz (ix_Fr X) /\ h13 q = wz wr /\ h22 q = wz (Z.shiftr (il_As (ix_L X) + 16) 3 + SHB)
  /\ h6 q = wz (ir_bits r0) /\ h5 q = wz (ir_have r0)
  /\ h11 q = wz (il_NI (ix_L X) + ir_next r) /\ h14 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h15 q = wz (ir_bits r) /\ h25 q = wz (ir_bits r) /\ h20 q = wz (ir_have r) /\ h23 q = wz (ir_hold r).   (* [pc-inflate 1.4 B v1] CHECK's NEEDBITS loop (       ..       ) keeps have in s4 = h20 and bits in s9 = h25 (1.3.1 s3 / s5): g-residue        s1 *)

Lemma checkG_loop : forall f X s c r0 r Σ q ms,
  ILOOPh RT X (mkW s c r0) Σ PC_CHECK_L q ms -> CKL X (is_wrap s) r0 r q ->   (* [N6a] *)
  ix_ok X -> IΣ RT X Σ -> REGS c r -> pulled r0 r -> 0 <= ir_have r0 < 2^31 -> 0 <= ir_bits r0 ->
  PATG X (mkW s c r) ->
  ir_bits r < 32 -> 32 <= ir_bits r + 8 * Z.of_nat f ->
  evt bsegs (NBGk RT X Σ s c (NEEDBITS_k f 32 (mkW s c r)) PC_CHECK_J (CKQ X (is_wrap s))) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HPL0 HAV0 HB0 HP HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct (PATG_bufsA X s c r HP) as (Pin & Pin1 & Pout & Pout1).
  pose proof HP as (Pw & PwbP & _ & _ & _ & Pwin & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_hasw] in Pw, Pwin.
  apply (id : _ -> hide _) in Pwin.
  destruct HL as (m & -> & HMEM & HA). unfold CKL in HQ. hred_in HQ.
  destruct HQ as (E1 & E13 & E22 & E6 & E5 & E11 & E14 & E15 & E20 & E19 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  pose proof (Zg_infl_defs.pulled_cursor r0 r HPL0) as (PC1 & PC2 & PC3 & PC4 & PC5).
  pose proof (Zg_infl_defs.pulled_eqs r0 r HPL0) as (Qp & Ql & Qi & Qo & Qr).
  assert (HAV : ir_have r < 2^31) by lia.
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.

  pose proof (munch_refl [(ix_spb X, ix_spb X + 568)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (WCF : wclient [(ix_spb X, ix_spb X + 568)] (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X))
    by (intros lo hi x [E|[]] Hx; exact (wclient_Wf RT X Σ XO HS lo hi x (or_introl E) Hx)).
  assert (AM : forall m', munch [(ix_spb X, ix_spb X + 568)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' [(ix_spb X, ix_spb X + 568)] (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact WCF]. }
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide. unfold PC_CHECK_L.
  zs. br_cases K2.
  2:{
      assert (H0 : ir_have r = 0) by lia.
      rewrite (Zg_infl_defs.NB_dry f 32 s c r) by lia.
      zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. if_true.
      rewrite ?(stub_zx32 (ir_have r0)) in FRM by lia. rewrite ?(stub_zx32 (ir_have r0)) by lia. rewrite ?(stub_shl3 (ir_have r0)) in FRM. rewrite ?(stub_shl3 (ir_have r0)).
      unfold hide in Pwin. unfold hide in RH.
      apply evt_done. right. exists r. split; [reflexivity|].
      rewrite <- Qp, <- Ql, <- Qi, <- Qo, <- Qr in *.
      replace (il_NI (ix_L X) + ir_next r0 + ir_have r0) with (il_NI (ix_L X) + ir_next r) in FRM by lia.
      eapply ILEAVE_intro; ired; try reflexivity; [ireg .. | | exact (AM _ MU WM)].
      ck_close_imeml RT AF m c. }

  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
  pose proof (pulled_trans r0 r (pullr c r) HB0 HPL0 HPL1) as HPL01.
  pose proof (Zg_infl_defs.pulled_eqs r0 (pullr c r) HPL01) as (Qp1 & Ql1 & Qi1 & Qo1 & Qr1).
  apply (id : _ -> hide _) in RH.
  zs. zs. zs. br_true. zs.
  destruct (xo_nich _ XO) as (p & k & INp & Hp1 & Hp2 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m p k HA ltac:(rewrite LV; exact INp))) as ACC.
  destruct (ACC (il_NI (ix_L X) + ir_next r - p) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (p + (il_NI (ix_L X) + ir_next r - p)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  pose proof (u8ro_read bsegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y10 y15 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 x13 x14 y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_CHECK_P) fc rv mm ro)) end).
  { intros y10 y15. unfold PC_CHECK_P. unfold iin in IN.
    pose proof (u8ro_read bsegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.

    zs. zs. clear RD. fold (iin m X) in IN. zs. zs. zs. zs. zs. zs. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia. rewrite ?swrap32_small by lia.
    zs. br_cases K3.
    *
      rewrite (Zg_infl_defs.NB_pull f 32 s c r) by lia. unfold hide in RH.
      eapply IH; [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
                 | unfold CKL; hred; rewrite E1, E2, E5, E6; repeat split; ireg
                 | exact XO | exact HS | exact HREGS1 | exact HPL01 | exact HAV0 | exact HB0 | exact (PATG_pulledA X s c r (pullr c r) HP HPL1)
                 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
    *
      rewrite (Zg_infl_defs.NB_pull f 32 s c r) by lia. rewrite (Zg_infl_defs.NB_done f 32 s c (pullr c r)) by (rewrite E6; lia).
      zs. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split.
      -- eapply ILOOPk_intro; try reflexivity; [| exact HA].
         eapply IMEMK_regs; [apply IMEMK_of_IMEM; exact HMEM| exact Qi1| exact Qo1| exact Qr1| exact Qp1| exact Ql1].
      -- unfold hide in RH. unfold CKQ. hred. rewrite E1, E2, E5, E6. repeat split; ireg. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Lemma checkG_nb : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_CHECK x11 x12 ms ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> 5 <= is_wrap s <= 7 ->   (* [N6a] *)
  evt bsegs (NBGk RT X Σ s c (NEEDBITS 32 (mkW s c r)) PC_CHECK_J (CKQ X (is_wrap s))) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HREGS HP WR.
  unfold arm_entry in HL. destruct HL as (x6 & x7 & x13 & x14 & x16 & x19 & x20 & x25 & x22 & x28 & x30 & x31 & F & fc & m & -> & HMEM & HA).
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & PwbP & _ & _ & _ & Pwin & Pin & Pin1 & Pout & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0] in Pw, Pwin, Pin, Pin1, Pout.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide. unfold PC_CHECK.

  zs. zs. zs. zs. zs. if_true. zs.   (* [P4        ]               = the wrap;                 *)
  remember (wz (is_wrap s)) as w13 eqn:Ew13.
  zs. ck_bnz_true w13 Ew13 WR. subst w13.
  zs. zs. br_cases K.   (* [N6a] wrap 5..7 *)
  -
    zs. zs. zs. zs. zs. zs. zs.
    rewrite Zg_infl_defs.NB_top. unfold hide in RH.
    eapply (checkG_loop 8%nat X s c r r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
      | unfold CKL; hred; repeat split; reflexivity
      | exact XO | exact HS | exact HREGS | exact (pulled_refl r Rh (conj RB RH)) | lia | lia | exact HP | lia
      | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
  -
    rewrite (Zg_infl_defs.NB_top), (Zg_infl_defs.NB_done 8 32 s c r) by lia.
    zs. zs. zs. zs. apply evt_done. left. eexists r, _. split; [reflexivity| split].
    + eapply ILOOPk_intro; try reflexivity; [exact (IMEMK_of_IMEM _ _ _ HMEM)| exact HA].
    + unfold CKQ. hred. repeat split; reflexivity.
Qed.

Lemma adler32_callG : forall (sp lo adler B : Z) (d : list byte)
    (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (len : Z),
  stk bsegs m lo sp -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  0 <= adler < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^47 -> Z.of_nat (length d) < 2^32 ->
  (B + Z.of_nat (length d) <= lo \/ sp <= B) ->
  bytes_at bsegs m B d -> acc bsegs m B (Z.of_nat (length d)) -> client_consts m -> mem_inv bsegs m ->
  len = Z.of_nat (length d) ->
  evt bsegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (adler32_z_spec adler B d) lo m)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz adler) (wz B) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_ADLER32) fc None m (seg_rom bsegs)).
Proof. intros. subst. apply ADLER32; assumption. Qed.

Lemma checkA_mid : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_CHECK_J q ms -> CKQ X (is_wrap s) r q -> 5 <= is_wrap s <= 7 ->   (* [N6a] *)
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> is_flags s = 0 -> adler_canon (is_check s) -> ir_out r = arr_len (ic_outbuf c) ->
  evt bsegs (fun ms' => exists q', ILOOPk RT X (mkW (chk_s3 s r (chk_ovA s c r)) (chk_c3 c r (chk_ovA s c r)) r) Σ PC_CHECK_T q' ms' /\ CKT X r q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ WR XO HS HREGS HP Pf0 HCK HOUT.
assert (WL4 : Z.land (is_wrap s) 4 = 4) by (assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct Hw as [E|[E|E]]; rewrite E; reflexivity).   (* [N6a] *)
  assert (WL4m : Z.land (Z.land (is_wrap s) 18446744073709551615) 4 = 4) by (assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct Hw as [E|[E|E]]; rewrite E; reflexivity).
  (* [P4        ]         lbu of the wrap's low byte, then and 4: the both lineage's `change .. (zx8 (wz 5)) ..` at a
     symbolic wrap *)
  assert (WZ8 : Z.land (bv_unsigned (zx8 (wz (is_wrap s)))) 4 = 4) by (assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct Hw as [E|[E|E]]; rewrite E; reflexivity).
  destruct HL as (m & -> & HMEM & HA).
  unfold CKQ in HQ. hred_in HQ. destruct HQ as (E26 & E13 & E22 & E20 & E19 & E23 & E1). subst. hred.
  pose proof HMEM as ((r0 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  destruct HCK as (CK1 & CK2 & CK3).
  assert (ECO : chk_out r = ir_put r).
  { unfold chk_out. rewrite HOUT, <- Rpl. replace (ir_put r + ir_left r - ir_left r) with (ir_put r) by lia. rewrite wrap32_id by lia. reflexivity. }
  assert (RPUT : 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) /\ Z.of_nat (length (ix_rest0 X)) < 2^31) by lia.
  assert (EOL : ir_out r - ir_left r = ir_put r) by lia.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in POB. clear Rin Pfl PL PHD HREGS PHW POW.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ck_W X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ck_W X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ck_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (ck_W_client X Σ XO HS)]. }
  unfold ck_W in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  rewrite Pf0 in GA.   (* [N6a] wrap stays symbolic *)
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide.
  unfold PC_CHECK_J.

  zs. zs. zs. zs. zs. if_true.
  zs. zs. zs. zs. zs. zs. rewrite !land_u32_small by lia. rewrite EOL. zs.

  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
  zs.

  zs. zs. zs. zs. zs. zs. if_true.   (* [pc-inflate 1.4 B v3]                 now comes right after ld a5,480: 1.4 has no ld a4,448 here (1.3.1        ) *)
  zs. zs. zs. zs. clear SEPNI SEPNO XOS XIS XSEP.
  rewrite ?WL4m, ?WL4. zs. first [if_false | br_false].   (* [N6a] wrap & 4 = 4 *)
  zs. zs. zs. br_cases K.
  -
    assert (EP : ir_put r = 0) by lia.
    assert (EOV : chk_ovA s c r = None) by (unfold chk_ovA; rewrite ECO, EP; reflexivity).
    rewrite EOV. unfold chk_s3, chk_c3, chk_s2, chk_c2. rewrite ECO. rewrite EP.
    zs. zs. if_true. zs. rd_subA GA 16%nat 0%nat 1%nat. zs. clear RD. zs. rewrite WZ8. zs. zs. if_true.   (* [P4        ]         and 4,         bnez; [pc-inflate 1.4 B v4] plus                       between them (1.4 moved the 448 load here) *)
    apply evt_done. eexists. split.
    { eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)].
      first [ (clear - RT AF FRM SAV FAK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd Pf0 Rn Rh Rnh Rp Rl Rpl RB Rli Rlo K CK1 CK2 CK3 EOL EP ECO RPUT HOUT LV FRS SP0 STK MI; ck_close_imemk RT AF m c) | ck_close_imemk RT AF m c ]. }
    unfold CKT. hred. repeat split; reflexivity.
  -
    assert (EP : 0 < ir_put r) by lia.
    unfold hide in POB.
    pose proof (av8_zlength (ic_outbuf c) (ir_put r) ltac:(lia)) as LAV.
    assert (EOV : chk_ovA s c r = Some (adler32_z_spec (is_check s) (il_NO (ix_L X)) (av8 (ic_outbuf c) (ir_put r)))).
    { unfold chk_ovA. rewrite ECO. replace (ir_put r =? 0) with false by (symmetry; apply Z.eqb_neq; lia). f_equal.
      unfold UPDATE_CHECK_bytes. rewrite Pf0. cbn [Z.eqb negb]. unfold iadler32_upd.
      rewrite (Zg_infl_pure.adler32_z_spec_any (is_check s) (il_NO (ix_L X)) _ (conj CK1 (conj CK2 CK3))) by lia.
      rewrite Zg_infl_pure.bZ_av8 by (first [lia | intros i Hi; apply POB; lia]). rewrite Z.sub_diag. reflexivity. }
    rewrite EOV. unfold chk_s3, chk_c3, chk_s2, chk_c2. rewrite ECO.

    zs. zs. zs. zs. zs. if_true.   (* [pc-inflate 1.4 B v3]                       now comes after the beq (1.3.1 loaded a4 at        ) *)
    zs. zs.
    zs. zs. zs. zs. zs. zs. zs.
    replace (il_NO (ix_L X) + ir_put r <? ir_put r) with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite xor_guard_sub by lia. cbn [Z.b2z]. change (Z.land (Z.lxor 0 18446744073709551615) 1) with 1.
    zs. zs. zs. if_true. zs. if_true.

    zs. zs. zs. if_true. zs. zs. zs. zs.
    zs. try replace (il_NO (ix_L X) + ir_put r + - ir_put r) with (il_NO (ix_L X)) by lia. try replace (il_NO (ix_L X) + ir_put r - ir_put r) with (il_NO (ix_L X)) by lia.

    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO0. pose proof (xo_os _ XO) as XOS0. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS0.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      cp_mid RT AF X Σ m mc MU XO HS HA CPA CPc;   (* n = 0: chunk or frame slot *)
      destruct (ix_out_home RT AF X Σ mc XO HS (AM mc MU WM) CPc) as (q & l & Hq1 & Hq2 & _ & ACC & _ & _ & INq);
      pose proof (acc_sub bsegs mc q l (il_NO (ix_L X)) (ir_put r) ACC ltac:(lia) ltac:(lia)) as ACCo; clear ACC CPc;
      pose proof OUT as OUTc; unfold iout in OUTc;
      lazymatch type of MU with munch ?W _ _ => apply (u8arr_transport bsegs W m mc) in OUTc end; [| exact MU| exact WM| rewrite Z_infl_defs.iout_bytes_length by lia; cbn [disjoint_from]; clear - XSt XNo XLay SEPNO0 XOS0; lia]
    end.
    pose proof (iout_prefix_bytesA _ (ix_L X) (ix_rest0 X) c (ir_put r) OUTc ltac:(lia)) as BY. clear OUTc SEPNO0 XOS0 Hq1 Hq2 INq.
    eapply evt_cut.
    { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
        apply (adler32_callG (ix_spb X) (ix_lo X) (is_check s) (il_NO (ix_L X)) (av8 (ic_outbuf c) (ir_put r)));
        [ first [exact STK| eapply stk_wmono'; [exact STK| exact WM]] | lia| lia| lia| lia| lia| rewrite LAV; lia| rewrite LAV; lia| rewrite LAV; lia
        | exact BY | rewrite LAV; exact ACCo
        | exact (af_client_consts RT AF Σ mc (AM mc MU WM))| assumption| rewrite LAV; reflexivity] end. }
    cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ma & -> & MUa & WMa & MI1 & STK1).
    rewrite (ret_pc_even 0xa3520) by lia.
    lazymatch type of MUa with munch _ ?mc _ => transport_after_call_fast bsegs mc ma MUa WMa end. clear MUa WMa.

    zs. zs. zs. zs. zs. zs. zs. if_true.
    zs. lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) => pose proof (ix_strm_apart RT AF X Σ mc XO HS (AM mc MU WM)) as [SEPNI SEPNO] end.
    pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
    zs.

    zs. zs. zs. zs. zs. if_true.
    zs. clear SEPNI SEPNO XOS XIS XSEP.

    zs. zs. if_true. zs. rd_subA GA 16%nat 0%nat 1%nat. zs. clear RD. zs. rewrite WZ8. zs. if_false.   (* [P4        ]         and 4,         beqz *)
    apply evt_done. eexists. split.
    { eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)].
      first [ (clear - RT AF FRM SAV FAK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd Pf0 Rn Rh Rnh Rp Rl Rpl RB Rli Rlo K CK1 CK2 CK3 EOL EP ECO RPUT HOUT LV FRS SP0 STK MI STK1 MI1; ck_close_imemk RT AF m c) | (clear - RT AF FRM SAV FAK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd Pf0 Rn Rh Rnh Rp Rl Rpl RB Rli Rlo K CK1 CK2 CK3 EOL EP ECO RPUT HOUT LV FRS SP0 STK1 MI1; ck_close_imemk RT AF m c) | (clear - RT AF FRM SAV FAK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd Pf0 Rn Rh Rnh Rp Rl Rpl RB Rli Rlo K CK1 CK2 CK3 EOL EP ECO RPUT HOUT LV FRS SP0 STK MI; ck_close_imemk RT AF m c) | ck_close_imemk RT AF m c ]. }
    unfold CKT. hred. repeat split; reflexivity.
Qed.

Lemma arm_CHECK_runA : forall s c r r1,
  5 <= is_wrap s <= 7 -> is_flags s = 0 -> NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1) ->   (* [N6a] *)
  arm_CHECK (mkW s c r) = chk_tail (chk_s3 s r1 (chk_ovA s c r1)) (chk_c3 c r1 (chk_ovA s c r1)) r1 (is_wrap s) (ZSWAP32 (ir_hold r1)).
Proof.
  intros s c r r1 Hw Hf HN. unfold chk_ovA.
  assert (EV : chk_v s r1 = ZSWAP32 (ir_hold r1)) by (unfold chk_v; rewrite Hf; reflexivity).
  destruct (Z.eqb_spec (chk_out r1) 0) as [E0|NE0].
  - rewrite (arm_CHECK_run_noupd s c r r1 ltac:(lia) HN (or_intror E0)). rewrite EV. reflexivity.
  - rewrite (arm_CHECK_run_upd s c r r1 ltac:(lia) HN ltac:(assert (E : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct E as [E|[E|E]]; rewrite E; discriminate) NE0). rewrite EV. reflexivity.
Qed.

Lemma checkA_tail : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_CHECK_T q ms -> CKT X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> is_flags s = 0 -> adler_canon (is_check s) ->
  5 <= is_wrap s <= 7 ->   (* [N6a] *)
  evt bsegs (fun ms' => IPOST RT X Σ (chk_tail s c r (is_wrap s) (ZSWAP32 (ir_hold r))) ms' /\ PATG X (wof (chk_tail s c r (is_wrap s) (ZSWAP32 (ir_hold r))))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP Pf0 HCK WR.
assert (WL4 : Z.land (is_wrap s) 4 = 4) by (assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct Hw as [E|[E|E]]; rewrite E; reflexivity).   (* [N6a] *)
  assert (WZ8 : Z.land (bv_unsigned (zx8 (wz (is_wrap s)))) 4 = 4) by (assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct Hw as [E|[E|E]]; rewrite E; reflexivity).
  destruct HL as (m & -> & HMEM & HA).
  unfold CKT in HQ. hred_in HQ. destruct HQ as (E26 & E14 & E15 & E20 & E19 & E23 & E1). subst. hred.
  pose proof HMEM as ((r0 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  destruct HCK as (CK1 & _).
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POB. apply (id : _ -> hide _) in POW. clear Rin Pfl PHW.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ck_W X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ck_W X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ck_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (ck_W_client X Σ XO HS)]. }
  unfold ck_W in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  rewrite Pf0 in GA.   (* [N6a] wrap stays symbolic *)
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof (ZSWAP32_range (ir_hold r)) as RZ.
  zhide.
  unfold PC_CHECK_T.

  (* [P4        ] the both side of the merge block: RT-both's tail has no wrap & 4 re-test here (checkA_mid's        
     ..         did it);         ..         the flags shadow check,         lw flags (0, so literal),         bnez *)
  zs. zs. zs. zs. if_true. zs. zs. zs. if_false.
  do 13 zs. rewrite zswap_clang by lia.

  zs. zs. zs. zs. zs. zs. if_true. zs.   (* [pc-inflate 1.4 B v6]                       now sits before the beqz (1.3.1         had none) *)
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
  zs. br_cases K.
  -
    unfold chk_tail. rewrite WL4. change (4 =? 0) with false.   (* [N6a] *) replace (ZSWAP32 (ir_hold r) =? is_check s) with false by (symmetry; apply Z.eqb_neq; exact K).
    cbn [negb andb]. unfold chk_r3, chk_out.
    zs. zs. zs. zs. if_true. zs. zs. zs.   (* [pc-inflate 1.4 B v7] BAD arm        : the slot-224 pointer is already in a3 (loaded at        ), so no ld a0,224 here (1.3.1        ) *)
    zs. zs. zs. if_true. zs. zs.
    zs. zs. zs. zs. zs. clear SEPNI SEPNO XOS XIS XSEP.
    zs.
    apply evt_done. split.
    + cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity.
      all: lazymatch goal with |- ART _ _ _ => exact (AM _ MU WM) | |- IMEM _ _ _ => idtac | |- _ => rewrite ?wrap32_id by lia; reflexivity end.
      (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd Pf0 Rn Rh Rnh Rp Rl Rpl RB Rli Rlo K CK1 RZ LV FRS SP0; ck_close_imem RT AF m c).
    + cbn [wof]. unfold hide in Pisr. eapply PATG_step_out; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0| left; left; exact Pf0]| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| ired; rewrite ?wrap32_id by lia; lia| reflexivity| | bk_keep]. exact Pisr.
  -
    unfold chk_tail. rewrite WL4. change (4 =? 0) with false.   (* [N6a] *) replace (ZSWAP32 (ir_hold r) =? is_check s) with true by (symmetry; apply Z.eqb_eq; exact K).
    cbn [negb andb]. rewrite (arm_LENGTH_skip (iset_mode s LENGTH) c _ (or_intror Pf0)). unfold done_w, chk_r3, chk_out.
    zs. zs. zs. zs. zs. zs.
    zs. zs. zs. if_true. zs. zs. zs.

    (* [P4        ] LENGTH's wrap test (              = the wrap,         bnez): zs does not return on a branch over a
       state-loaded word, so the wrap is remembered and the branch resolved by hand *)
    zs. zs. zs. zs. zs. if_true. zs.
    remember (wz (is_wrap s)) as w14 eqn:Ew14.
    zs. zs. ck_bnz_true w14 Ew14 WR. subst w14.   (* [pc-inflate 1.4 B v8]                       now sits between the lw a4 and the bnez (1.3.1 loaded it after, at        ) *)
    zs. zs. zs. zs. if_true. zs. zs. if_false. zs.

    zs. zs. zs. if_false. zs. zs. zs. zs. zs. zs. zs. zs. if_true. clear SEPNI SEPNO XOS XIS XSEP.
    apply evt_done. split.
    + cbn [IPOST]. eapply ILEAVE_intro; ired; try reflexivity; try ireg.
      all: lazymatch goal with |- ART _ _ _ => exact (AM _ MU WM) | |- IMEML _ _ _ => idtac | |- _ => rewrite ?wrap32_id by lia; reflexivity end.
      eapply (IMEML_of_IMEM X _ _ (irset_out (irset_out r (wrap32 (ir_out r - ir_left r))) (ir_left r))); [| reflexivity..]. (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd Pf0 Rn Rh Rnh Rp Rl Rpl RB Rli Rlo K CK1 RZ LV FRS SP0; ck_close_imem RT AF m c).
    + cbn [wof]. unfold hide in Pisr. eapply PATG_step_out; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0| left; left; exact Pf0]| unfold DONE, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| ired; rewrite ?wrap32_id by lia; lia| reflexivity| | bk_keep]. exact Pisr.
Qed.

(** [N6a] CHECK at a zlib stream (wrap 5..7, flags 0): c14's proof at wrap 5, now at every wrap 5..7 *)
Lemma checkA_z : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_CHECK x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV (mkW s c r) -> PATG X (mkW s c r) ->
  is_mode s = CHECK -> 5 <= is_wrap s <= 7 -> is_flags s = 0 ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_CHECK (mkW s c r)) ms' /\ PATG X (wof (arm_CHECK (mkW s c r)))) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HW HP HM WR Pz.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in HCORE, HREGS, HMF, HWF, HWB.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POB & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Pw, Pwb, Phd, Pfl, Pgz, Pwin, Pin, Pin1, Pout, Pout1, Pisr, POB.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (left; left; exact Pz).
  rewrite HM in HMF, HWF. unfold MF, WF in HMF, HWF. cbn in HMF, HWF. destruct HMF as [_ HCK].
  assert (HCKz : adler_canon (is_check s)) by (first [exact (HCK Pz) | exact (HCK Pf0) | exact HCK]).

  eapply evt_cut; [exact (checkG_nb X s c r Σ x11 x12 ms HL XO HS HREGS HP WR)|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
  2:{
      rewrite (arm_CHECK_dry s c r _ ltac:(lia) EN). apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct (Zg_infl_defs.NBG_leave_facts c 32 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). exact (PATG_pulledA X s c r r1 HP HPL). }
  rewrite (arm_CHECK_runA s c r r1 WR Pz EN).

  destruct (Zg_infl_defs.NBG_run_facts c 32 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & _).
  destruct HPL as (k & _ & _ & _ & _ & _ & _ & _ & EPUT & ELEFT & _ & EOUT & _).
  assert (HP1 : PATG X (mkW s c r1)) by (eapply PATG_regs; [exact HP| assumption..]).
  assert (HOUT1 : ir_out r1 = arr_len (ic_outbuf c)) by (rewrite EOUT; exact HWF).

  eapply evt_cut; [exact (checkA_mid X s c r1 Σ q1 ms1 HJ HQ1 WR XO HS HREGS1 HP1 Pz HCKz HOUT1)|].
  intros ms2 (q2 & HJ2 & HQ2).
  destruct (chk_c3_facts c r1 (chk_ovA s c r1)) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10).
  destruct (chk_s3_eq s r1 (chk_ovA s c r1)) as (t & ck & ES3 & Rt & Eck).
  assert (EW3 : is_wrap (chk_s3 s r1 (chk_ovA s c r1)) = is_wrap s) by (rewrite ES3; reflexivity).
  rewrite <- EW3.
  apply (checkA_tail X _ _ r1 Σ q2 ms2 HJ2 HQ2 XO HS).
  - unfold REGS in *. rewrite F5, F6. exact HREGS1.
  - rewrite ES3. eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| left; left; exact Pz| cbn; rewrite HM; unfold CHECK, FLAGS, HCRC; lia| reflexivity| exact F5| exact F6| reflexivity| reflexivity| reflexivity| reflexivity| cbn [is_mode iset_check iset_total]; rewrite HM; reflexivity| | bk_keep]. exact Pisr.
  - rewrite ES3. exact Pz.
  - rewrite ES3. cbn [is_check iset_check]. rewrite Eck. unfold chk_ovA. destruct (chk_out r1 =? 0); [exact HCKz|].
    unfold UPDATE_CHECK_bytes. rewrite Pz. cbn [Z.eqb negb]. apply adler32_model_canon.
- rewrite EW3. exact WR.
Qed.
(** [N6a] the model's CHECK at wrap 0 (raw): no trailer, mode := LENGTH, then LENGTH's skip (plain W5N arm_CHECK_raw) *)
Lemma arm_CHECK_rawA : forall s c r, is_wrap s = 0 -> arm_CHECK (mkW s c r) = ALeave (done_w (iset_mode s LENGTH) c r).
Proof.
  intros s c r H. unfold arm_CHECK. mstep1 (@gs_eq inflate_state).
  rewrite (proj2 (Z.eqb_eq _ _) H). cbn [negb].
  mstep1 (@aret_eq bool). mstep1 set_mode_eq.
  apply arm_LENGTH_skip. left. exact H.
Qed.

(** [N6a] CHECK at wrap 0 (raw), at RT-both [P4        ]: wrap's shadow and load (       ..       ), bnez not taken,
                      (mode := LENGTH), then LENGTH's own wrap test (       ..) and DONE (       ), the leave *)
Lemma checkA_raw : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_CHECK x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV (mkW s c r) -> PATG X (mkW s c r) ->
  is_mode s = CHECK -> is_wrap s = 0 ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_CHECK (mkW s c r)) ms' /\ PATG X (wof (arm_CHECK (mkW s c r)))) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HW HP HM W0.
  destruct HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  rewrite (arm_CHECK_rawA s c r W0). unfold done_w.
  assert (RMODE : 0 <= is_mode s < 2^31) by (rewrite HM; unfold CHECK; lia).
  apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear HCORE HWF HWB Pfl Pgz RH Rin PHW.
  iarm_open HL. fold (iin m X) in IN. ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  rewrite W0 in GA.
  zhide.
  unfold PC_CHECK.
  (* [P4        ] re-walked at the RT-both PCs:         ..         the wrap's shadow, load (0, a literal) and bnez not
     taken,                  ;         ..         mode := LENGTH (no next move at RT-both); LENGTH's wrap test
             ..        , j DONE        ; DONE stores the mode and leaves (lengthB_skip0's steps) *)
  zs. zs. zs. zs. zs. if_true. zs. zs. if_false. zs.
  zs. zs. zs. if_true. zs. zs.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  zs. zs. zs. zs. zs. if_true. zs. zs. zs. if_false.   (* [pc-inflate 1.4 B v9] LENGTH's wrap test:                       sits between the lw a4 and the bnez at 1.4 *)
  zs. zs. zs. zs. if_false. zs. zs.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  zs. zs. zs. zs. zs. if_true.
  assert (HWBl : is_window_blk s <> None -> is_wbits s = ix_wb X) by (intros _; exact Pwb).
  apply evt_done. split.
  + cbn [IPOST]. eapply ILEAVE_intro; unfold iset_mode, irset_ret; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    ck_close_imeml RT AF m c.   (* [P4        ] base-b2's exact leave frame (lengthB_skip0's lv_close_imeml shape) *)
    all: ireg.
  + cbn [wof]. unfold hide in Pisr. eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold DONE, FLAGS, HCRC; cbn; lia| reflexivity..| exact Pisr| bk_keep].
Qed.
(** [P4        ] CHECK's middle at a gzip stream (wrap 5..7, flags GZF), re-walked at RT-both from checkA_mid: the same
    steps, except that the flags word is symbolic, so         beqz (flags = 0 -> adler32 at        ) is resolved by hand
    as not taken (zs does not return on a branch over a state-loaded word), and the check update is crc32:         the
    UBSan guard,         ..         the check's shadow and load,                           (CrcB_wrap's
    crc32_specB_iface), back at        ,          ; then checkA_mid's common tail to PC_CHECK_T *)
Lemma checkA_mid_gz : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_CHECK_J q ms -> CKQ X (is_wrap s) r q -> 5 <= is_wrap s <= 7 ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> Zg_infl_defs.GZS (is_flags s) (is_check s) -> ir_out r = arr_len (ic_outbuf c) ->
  evt bsegs (fun ms' => exists q', ILOOPk RT X (mkW (chk_s3 s r (chk_ovA s c r)) (chk_c3 c r (chk_ovA s c r)) r) Σ PC_CHECK_T q' ms' /\ CKT X r q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ WR XO HS HREGS HP GZ HOUT.
  pose proof GZ as ((GZ1 & GZ2 & GZ3) & CKR).
  assert (WL4 : Z.land (is_wrap s) 4 = 4) by (assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct Hw as [E|[E|E]]; rewrite E; reflexivity).
  assert (WL4m : Z.land (Z.land (is_wrap s) 18446744073709551615) 4 = 4) by (assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct Hw as [E|[E|E]]; rewrite E; reflexivity).
  assert (WZ8 : Z.land (bv_unsigned (zx8 (wz (is_wrap s)))) 4 = 4) by (assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct Hw as [E|[E|E]]; rewrite E; reflexivity).
  destruct HL as (m & -> & HMEM & HA).
  unfold CKQ in HQ. hred_in HQ. destruct HQ as (E26 & E13 & E22 & E20 & E19 & E23 & E1). subst. hred.
  pose proof HMEM as ((r0 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (ECO : chk_out r = ir_put r).
  { unfold chk_out. rewrite HOUT, <- Rpl. replace (ir_put r + ir_left r - ir_left r) with (ir_put r) by lia. rewrite wrap32_id by lia. reflexivity. }
  assert (RPUT : 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) /\ Z.of_nat (length (ix_rest0 X)) < 2^31) by lia.
  assert (EOL : ir_out r - ir_left r = ir_put r) by lia.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in POB. clear Rin Pfl PL PHD HREGS PHW POW.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ck_Wz X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ck_Wz X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ck_Wz X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (ck_Wz_client X Σ XO HS)]. }
  unfold ck_Wz in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide.
  unfold PC_CHECK_J.

  zs. zs. zs. zs. zs. if_true.
  zs. zs. zs. zs. zs. zs. rewrite !land_u32_small by lia. rewrite EOL. zs.

  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
  zs.

  zs. zs. zs. zs. zs. zs. if_true.   (* [pc-inflate 1.4 B v3]                 now comes right after ld a5,480: 1.4 has no ld a4,448 here (1.3.1        ) *)
  zs. zs. zs. zs. clear SEPNI SEPNO XOS XIS XSEP.
  rewrite ?WL4m, ?WL4. zs. first [if_false | br_false].   (* wrap & 4 = 4 *)
  zs. zs. zs. br_cases K.
  -
    assert (EP : ir_put r = 0) by lia.
    assert (EOV : chk_ovA s c r = None) by (unfold chk_ovA; rewrite ECO, EP; reflexivity).
    rewrite EOV. unfold chk_s3, chk_c3, chk_s2, chk_c2. rewrite ECO. rewrite EP.
    zs. zs. if_true. zs. rd_subA GA 16%nat 0%nat 1%nat. zs. clear RD. zs. rewrite WZ8. zs. zs. if_true.   (*         and 4,         bnez; [pc-inflate 1.4 B v4] plus                       between them *)
    apply evt_done. eexists. split.
    { eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)].
      first [ (clear - RT AF FRM SAV FAK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd GZ1 GZ2 GZ3 CKR Rn Rh Rnh Rp Rl Rpl RB Rli Rlo K EOL EP ECO RPUT HOUT LV FRS SP0 STK MI; ck_close_imemk RT AF m c) | ck_close_imemk RT AF m c ]. }
    unfold CKT. hred. repeat split; reflexivity.
  -
    assert (EP : 0 < ir_put r) by lia.
    unfold hide in POB.
    pose proof (av8_zlength (ic_outbuf c) (ir_put r) ltac:(lia)) as LAV.
    assert (EOV : chk_ovA s c r = Some (crc32_upd (is_check s) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZChkAdl.bZ (av8 (ic_outbuf c) (ir_put r))))).
    { unfold chk_ovA. rewrite ECO. replace (ir_put r =? 0) with false by (symmetry; apply Z.eqb_neq; lia). f_equal.
      unfold UPDATE_CHECK_bytes. replace (is_flags s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
      rewrite Zg_infl_pure.bZ_av8 by (first [lia | intros i Hi; apply POB; lia]). rewrite Z.sub_diag. reflexivity. }
    rewrite EOV. unfold chk_s3, chk_c3, chk_s2, chk_c2. rewrite ECO.

    zs. zs. zs. zs. zs. if_true.   (* [pc-inflate 1.4 B v3]                       now comes after the beq (1.3.1 loaded a4 at        ) *)
    zs.   (*               = the flags word *)
    remember (wz (is_flags s)) as fv eqn:Efv.
    zs.
    zs. zs. zs. zs. zs. zs. zs.
    replace (il_NO (ix_L X) + ir_put r <? ir_put r) with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite xor_guard_sub by lia. cbn [Z.b2z]. change (Z.land (Z.lxor 0 18446744073709551615) 1) with 1.
    zs. zs. zs.   (*                : flags <> 0, not taken *)
    assert (KF : bv_eqb fv (wz 0) = false)
      by (clear - Efv GZ1; subst fv; apply Bool.not_true_is_false; intro KF; apply bv_eqb_eq in KF; apply (f_equal bv_unsigned) in KF;
          rewrite !unsigned_lit in KF by lia; lia).
    rewrite KF. clear KF. try if_false. subst fv.   (* the rewrite leaves the pc reduced *)
    zs. if_true.   (*         the UBSan guard *)

    zs. zs. zs. if_true. zs. zs. zs. zs.
    zs. try replace (il_NO (ix_L X) + ir_put r + - ir_put r) with (il_NO (ix_L X)) by lia. try replace (il_NO (ix_L X) + ir_put r - ir_put r) with (il_NO (ix_L X)) by lia.

    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO0. pose proof (xo_os _ XO) as XOS0. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS0.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      cp_mid RT AF X Σ m mc MU XO HS HA CPA CPc;   (* n = 0: chunk or frame slot *)
      destruct (ix_out_home RT AF X Σ mc XO HS (AM mc MU WM) CPc) as (q & l & Hq1 & Hq2 & _ & ACC & _ & _ & INq);
      pose proof (acc_sub bsegs mc q l (il_NO (ix_L X)) (ir_put r) ACC ltac:(lia) ltac:(lia)) as ACCo; clear ACC CPc;
      pose proof OUT as OUTc; unfold iout in OUTc;
      lazymatch type of MU with munch ?W _ _ => apply (u8arr_transport bsegs W m mc) in OUTc end; [| exact MU| exact WM| rewrite Z_infl_defs.iout_bytes_length by lia; cbn [disjoint_from]; clear - XSt XNo XLay SEPNO0 XOS0; lia]
    end.
    pose proof (iout_prefix_bytesA _ (ix_L X) (ix_rest0 X) c (ir_put r) OUTc ltac:(lia)) as BY. clear OUTc SEPNO0 XOS0 Hq1 Hq2 INq.
    eapply evt_cut.
    { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
        apply (crc32_specB_iface RT AF Σ (ix_lo X) (is_check s) (il_NO (ix_L X)) (av8 (ic_outbuf c) (ir_put r)));
        [ assumption
        | exact (af_client_consts RT AF Σ mc (AM mc MU WM))
        | exact (AM mc MU WM)
        | rewrite SP0; lia
        | rewrite EUB; first [exact STK| eapply stk_wmono'; [exact STK| exact WM]]
        | rewrite EUB; unfold Zg_crc32_ifaceB.ZB_CRC32_STACK; lia
        | rewrite EUB; unfold USTACK_TOP; lia
        | lia | lia | rewrite LAV; lia | rewrite LAV; lia | left; rewrite LAV; lia
        | exact BY | rewrite LAV; exact ACCo
        | reflexivity | reflexivity | rewrite LAV; reflexivity ] end. }
    cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ma & -> & MUa & WMa & MI1 & STK1).
    rewrite EUB in MUa, STK1.
    rewrite (ret_pc_even 0xa308c) by lia.
    lazymatch type of MUa with munch _ ?mc _ => transport_after_call_fast bsegs mc ma MUa WMa end. clear MUa WMa.
    zs.   (*                   *)

    zs. zs. zs. zs. zs. zs. zs. if_true.
    zs. lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) => pose proof (ix_strm_apart RT AF X Σ mc XO HS (AM mc MU WM)) as [SEPNI SEPNO] end.
    pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
    zs.

    zs. zs. zs. zs. zs. if_true.
    zs. clear SEPNI SEPNO XOS XIS XSEP.

    zs. zs. if_true. zs. rd_subA GA 16%nat 0%nat 1%nat. zs. clear RD. zs. rewrite WZ8. zs. if_false.   (*         and 4,         beqz *)
    apply evt_done. eexists. split.
    { eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)].
      first [ (clear - RT AF FRM SAV FAK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd GZ1 GZ2 GZ3 CKR Rn Rh Rnh Rp Rl Rpl RB Rli Rlo K EOL EP ECO RPUT HOUT LV FRS SP0 STK1 MI1; ck_close_imemk RT AF m c) | ck_close_imemk RT AF m c ]. }
    unfold CKT. hred. repeat split; reflexivity.
Qed.
(** [P4        ] CHECK's tail at a gzip stream (wrap 5..7, flags GZF), re-walked at RT-both from checkA_tail: flags set,
    so                    to         with a1 = hold (no ZSWAP32: inflate.c `state->flags ? hold : ZSWAP32(hold)`; the
    flags word is symbolic, so the branch is resolved by hand); hold against the check (        bne): BAD (incorrect
    data check, checkA_tail's steps), or INITBITS, next to the frame, mode := LENGTH (        ..        ) and LENGTH
    from PC_LENGTH with the home registers (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_lengthA.lengthB_gzh). Plain twin: W5N check_tail_gz *)
Lemma checkA_tail_gz : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_CHECK_T q ms -> CKT X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> Zg_infl_defs.GZS (is_flags s) (is_check s) ->
  5 <= is_wrap s <= 7 ->
  evt bsegs (fun ms' => IPOST RT X Σ (chk_tail s c r (is_wrap s) (ir_hold r)) ms' /\ PATG X (wof (chk_tail s c r (is_wrap s) (ir_hold r)))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP GZ WR.
  pose proof GZ as ((GZ1 & GZ2 & GZ3) & CKR).
  assert (WL4 : Z.land (is_wrap s) 4 = 4) by (assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct Hw as [E|[E|E]]; rewrite E; reflexivity).
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (left; right; exact GZ).
  destruct HL as (m & -> & HMEM & HA).
  unfold CKT in HQ. hred_in HQ. destruct HQ as (E26 & E14 & E15 & E20 & E19 & E23 & E1). subst. hred.
  pose proof HMEM as ((r0 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (REGS4 : REGS c (irset_bits (irset_hold (chk_r3 r) 0) 0)).
  { unfold chk_r3, REGS, HB. ired. change (2 ^ 0) with 1.
    split; [exact Rn|]. split; [exact Rh|]. split; [exact Rnh|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [lia|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  pose proof XO as XO0.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POB. apply (id : _ -> hide _) in POW. clear Rin Pfl PHW.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ck_W X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ck_W X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ck_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (ck_W_client X Σ XO HS)]. }
  unfold ck_W in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide.
  unfold PC_CHECK_T.

  (*         ..         the flags shadow check,               = the flags word (symbolic),               = hold,
                            *)
  zs. zs. zs. zs. if_true. zs.
  remember (wz (is_flags s)) as fv eqn:Efv.
  zs. zs. ck_bnz_true fv Efv GZ1. subst fv.

  zs. zs. zs. zs. zs. zs. if_true. zs.   (* [pc-inflate 1.4 B v6]                       now sits before the beqz (1.3.1         had none) *)
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
  zs. br_cases K.
  -
    unfold chk_tail. rewrite WL4. change (4 =? 0) with false. replace (ir_hold r =? is_check s) with false by (symmetry; apply Z.eqb_neq; exact K).
    cbn [negb andb]. unfold chk_r3, chk_out.
    zs. zs. zs. zs. if_true. zs. zs. zs.   (* [pc-inflate 1.4 B v7] BAD arm        : the slot-224 pointer is already in a3 (loaded at        ), so no ld a0,224 here (1.3.1        ) *)
    zs. zs. zs. if_true. zs. zs.
    zs. zs. zs. zs. zs. clear SEPNI SEPNO XOS XIS XSEP.
    zs.
    apply evt_done. split.
    + cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity.
      all: lazymatch goal with |- ART _ _ _ => exact (AM _ MU WM) | |- IMEM _ _ _ => idtac | |- _ => rewrite ?wrap32_id by lia; reflexivity end.
      (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd Pf0 GZ1 GZ2 GZ3 CKR Rn Rh Rnh Rp Rl Rpl RB Rli Rlo K LV FRS SP0; ck_close_imem RT AF m c).
    + cbn [wof]. unfold hide in Pisr. eapply PATG_step_out; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0| left; left; exact Pf0]| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| ired; rewrite ?wrap32_id by lia; lia| reflexivity| | bk_keep]. exact Pisr.
  -
    unfold chk_tail. rewrite WL4. change (4 =? 0) with false. replace (ir_hold r =? is_check s) with true by (symmetry; apply Z.eqb_eq; exact K).
    cbn [negb andb].
    zs. zs. zs. zs. zs. zs.
    zs. zs. zs. if_true. zs. zs. zs.
    clear SEPNI SEPNO XOS XIS XSEP.
    eapply (lengthB_gzh RT AF X (iset_mode s LENGTH) c (irset_bits (irset_hold (chk_r3 r) 0) 0) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
    + eapply ILOOPh_intro; try reflexivity; [| exact (AM _ MU WM)].
      unfold chk_r3, chk_out. ck_close_imem RT AF m c.
    + unfold hhome, chk_r3, chk_out. hred. ired. repeat split; try reflexivity; try ireg.
    + exact XO0.
    + exact HS.
    + exact REGS4.
    + unfold hide in Pisr. eapply PATG_step_out; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0| left; left; exact Pf0]| unfold LENGTH, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| unfold chk_r3, chk_out; ired; rewrite ?wrap32_id by lia; lia| reflexivity| | bk_keep]. exact Pisr.
    + exact WR.
    + exact GZ.
Qed.
(** [N6a] the model's CHECK past NEEDBITS at a gzip stream: chk_v = hold (no ZSWAP32) *)
Lemma arm_CHECK_runA_gz : forall s c r r1,
  5 <= is_wrap s <= 7 -> 0 < is_flags s -> NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1) ->
  arm_CHECK (mkW s c r) = chk_tail (chk_s3 s r1 (chk_ovA s c r1)) (chk_c3 c r1 (chk_ovA s c r1)) r1 (is_wrap s) (ir_hold r1).
Proof.
  intros s c r r1 Hw Hf HN. unfold chk_ovA.
  assert (EV : chk_v s r1 = ir_hold r1) by (unfold chk_v; replace (is_flags s =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
  destruct (Z.eqb_spec (chk_out r1) 0) as [E0|NE0].
  - rewrite (arm_CHECK_run_noupd s c r r1 ltac:(lia) HN (or_intror E0)). rewrite EV. reflexivity.
  - rewrite (arm_CHECK_run_upd s c r r1 ltac:(lia) HN ltac:(assert (E : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct E as [E|[E|E]]; rewrite E; discriminate) NE0). rewrite EV. reflexivity.
Qed.

(** [N6a] CHECK at a gzip stream (wrap 5..7, flags GZF) *)
Lemma checkA_gz : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_CHECK x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV (mkW s c r) -> PATG X (mkW s c r) ->
  is_mode s = CHECK -> 5 <= is_wrap s <= 7 -> Zg_infl_defs.GZS (is_flags s) (is_check s) ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_CHECK (mkW s c r)) ms' /\ PATG X (wof (arm_CHECK (mkW s c r)))) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HW HP HM WR GZ.
  pose proof GZ as ((GZ1 & GZ2 & GZ3) & CKR).
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in HCORE, HREGS, HMF, HWF, HWB.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POB & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Pw, Pwb, Phd, Pfl, Pgz, Pwin, Pin, Pin1, Pout, Pout1, Pisr, POB.
  rewrite HM in HWF. unfold WF in HWF. cbn in HWF.

  eapply evt_cut; [exact (checkG_nb X s c r Σ x11 x12 ms HL XO HS HREGS HP WR)|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
  2:{
      rewrite (arm_CHECK_dry s c r _ ltac:(lia) EN). apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct (Zg_infl_defs.NBG_leave_facts c 32 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). exact (PATG_pulledA X s c r r1 HP HPL). }
  rewrite (arm_CHECK_runA_gz s c r r1 WR ltac:(lia) EN).

  destruct (Zg_infl_defs.NBG_run_facts c 32 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & _).
  destruct HPL as (k & _ & _ & _ & _ & _ & _ & _ & EPUT & ELEFT & _ & EOUT & _).
  assert (HP1 : PATG X (mkW s c r1)) by (eapply PATG_regs; [exact HP| assumption..]).   (* [P4        ] checkA_z's form *)
  assert (HOUT1 : ir_out r1 = arr_len (ic_outbuf c)) by (rewrite EOUT; exact HWF).
  pose proof HP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (POB1 & _) & _). cbn [w_s w_c w_r] in POB1.   (* [P4        ] + bk_ok *)
  pose proof HREGS1 as (_ & _ & _ & Rp1 & Rl1 & Rpl1 & _ & _ & _ & Rlo1).
  assert (ECO1 : chk_out r1 = ir_put r1).
  { unfold chk_out. rewrite HOUT1, <- Rpl1. replace (ir_put r1 + ir_left r1 - ir_left r1) with (ir_put r1) by lia. rewrite wrap32_id by lia. reflexivity. }

  eapply evt_cut; [exact (checkA_mid_gz X s c r1 Σ q1 ms1 HJ HQ1 WR XO HS HREGS1 HP1 GZ HOUT1)|].
  intros ms2 (q2 & HJ2 & HQ2).
  destruct (chk_c3_facts c r1 (chk_ovA s c r1)) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10).
  destruct (chk_s3_eq s r1 (chk_ovA s c r1)) as (t & ck & ES3 & Rt & Eck).
  assert (EW3 : is_wrap (chk_s3 s r1 (chk_ovA s c r1)) = is_wrap s) by (rewrite ES3; reflexivity).
  assert (GZ3s : Zg_infl_defs.GZS (is_flags s) ck).
  { split; [exact (proj1 GZ)|]. rewrite Eck. unfold chk_ovA. destruct (chk_out r1 =? 0); cbv beta iota; [exact CKR|].
    unfold UPDATE_CHECK_bytes. replace (is_flags s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.crc32_upd_range. intros b Hb.
    eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.arr_slice_In; [|exact Hb].
    intros i Hi. apply POB1. lia. }
  rewrite <- EW3.
  apply (checkA_tail_gz X _ _ r1 Σ q2 ms2 HJ2 HQ2 XO HS).
  - unfold REGS in *. rewrite F5, F6. exact HREGS1.
  - rewrite ES3. eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| left; right; exact GZ3s| cbn; rewrite HM; unfold CHECK, FLAGS, HCRC; lia| reflexivity| exact F5| exact F6| reflexivity| reflexivity| reflexivity| reflexivity| cbn [is_mode iset_check iset_total]; rewrite HM; reflexivity| | bk_keep]. exact Pisr.   (* [P4        ] checkA_z's form *)
  - rewrite ES3. exact GZ3s.
  - rewrite EW3. exact WR.
Qed.

(** [N6a] CHECK at every wrap / flags PATG allows: raw (wrap 0), zlib (flags 0) and gzip (GZF) *)
Lemma arm_CHECK_okG : forall flush, arm_stmtg RT flush CHECK PC_CHECK arm_CHECK.
Proof.
  intros flush X [s c r] Σ x11 x12 ms _ HL XO HS HW HT HP HM. cbn [w_s] in HM.
  pose proof HP as (Pw & _ & _ & Pfl & _). cbn [w_s w_c w_r] in Pw, Pfl.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  destruct Pw as [W0|WR].
  - exact (checkA_raw X s c r Σ x11 x12 ms HL XO HS HW HP HM W0).
  - assert (WR' : 5 <= is_wrap s <= 7) by (destruct WR as [E|[E|E]]; lia).
    destruct Pf0 as [[Pz|GZ]|(W0 & _)].
    + exact (checkA_z X s c r Σ x11 x12 ms HL XO HS HW HP HM WR' Pz).
    + exact (checkA_gz X s c r Σ x11 x12 ms HL XO HS HW HP HM WR' GZ).
    + exfalso. lia.
Qed.
End A_CHECK.
