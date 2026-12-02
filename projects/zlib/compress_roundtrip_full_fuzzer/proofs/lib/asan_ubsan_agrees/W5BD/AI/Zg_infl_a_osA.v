(* W5BD clone (                       ): W5BR/AI/Zg_infl_a_osA.v md5                                  with W5BR -> W5BD (whole identifiers) *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BD twin (       ,           ;           s1 (a)):                    RENAME from                         md5                                  *)
(*                         (          s1, route (S)+(Z); unit-d's list row 8): W5BD/AI/Zg_infl_a_osA, inflate's OS arm
   on RT-both's image (B), over             's n = 0-merged clones.  Plan: A's live W5AD/AI/Zg_infl_a_osA (ce77be51).
   B's own template for the loop: W5BD/AI/Zg_infl_a_head1A's headG_loop (the same NEEDBITS loop shape, B's records).
   Steps through zrun_to (                                    , as is).  DEV DRAFT r1: the loop only. *)
(** * OS at B (B's code from the ProcessOversight image,                              ):
    -         PC_OS: a1 := 15, s7 := have (a7), t1 := bits (t0), a0 := next (frame slot 536); bits <= 15 -> the
      NEEDBITS 16 entry         (five moves into the loop head        ), else the             ;
    - the loop         (osB_loop): bnez s7 (have) else the dry exit         (next := next r0 + have r0 into slot 536,
      bits := bits r0 + 8 have r0, to the leave); the UBSan pointer check (add a6,a1,1; li a7,2; bgeu), the shadow
      check, the pull (                    ; hold s8 += byte << bits; s7 -= 1), bltu (old bits < 8) back, else        . *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZChecksum.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_gzh_model.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_gzh_kit.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_zriA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_tabA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_lvkitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_defsLA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.R_cache_defs_x.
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
Local Notation pullr := RefInflateArmLib.pullr.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_os0A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_hbufA.   (* unit-d's row 1 (DEV dep bd1 15300b3b) *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zg_crc32_ifaceB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_exlenA.   (* row 7, FINAL: ELSK / ELON by exact *)

(** image-free helpers A's header texts take from HCRC / EXLEN (W5AD/AI hcrcA zx8_litA, exlenA le1_wz_anyA /
    byte_wrap8A / wrap8_rangeA), here under B names until those rows land *)
Lemma zx8_litB : forall z, 0 <= z < 2^64 -> bv_unsigned (zx8 (Z_to_bv 64 z)) = z mod 2^8.
Proof.
  intros z Hz. unfold zx8. rewrite (unsigned_lit z) by lia.
  pose proof (Z.mod_pos_bound z (2^8) ltac:(lia)). apply unsigned_lit. lia.
Qed.
Lemma le1_wz_anyB : forall z, le1 (wz z) = [Z_to_bv 8 z].
Proof.
  intros z. unfold le1. cbn [Z_to_le_bytes]. f_equal. apply bv_eq. rewrite !Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  Z.div_mod_to_equations. lia.
Qed.
Lemma byte_wrap8B : forall z, bv_unsigned (Z_to_bv 8 z) = wrap8 z.
Proof.
  intros z. rewrite Z_to_bv_unsigned. unfold wrap8, bv_wrap, bv_modulus. cbn [Z.of_N].
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity.
Qed.
Lemma wrap8_rangeB : forall z, 0 <= wrap8 z < 256.
Proof.
  intros z. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound z (2^8) ltac:(lia)). lia.
Qed.

(** unit-d's hb_close_imem at B's frame record: 8 junk slots (j0 j8 j16 j232 j320 j544 j552), not A's 6 *)
Ltac hb_close_imemB RT AF m c :=
  lazymatch goal with |- IMEM ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
  hb_close_common RT AF X Σ m m1 MU WM XO HS HA IMEM_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) _ |- _ => do 7 eexists; unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM end)
  end end.

(** A's W5AD/AI exlenA hk_close (       's hgz_close) at B and at IMEM: B's leave and EXLEN's loop read the frame's
    next, so the close is EXACT (no irset_next), with B's 8 junk slots.  The caller has moved every group to m1, proved
    the fake frame as FAK2 and split XFr (XFr3 : Fr + 64 <= lo) *)
Ltac hk_closeB RT AF X Σ m m1 MU WM XO HS HA FAK2 :=
  let gst := first [ assumption
                   | lazymatch goal with |- ?P _ _ _ _ => unfold P in *; ired; assumption end
                   | lazymatch goal with |- ?P _ => unfold P in *; ired; assumption end ] in
  apply IMEM_intro; ired;
  [ lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) _ |- _ =>
      do 7 eexists; unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM end
  | eapply isaved_munch; [eassumption| exact MU| exact WM
      | maW_cases; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _,
                                       XFr3 : ix_Fr X + 64 <= ix_lo X |- _ => clear - XSt XLay XAs XNo XFr3; lia end
      | lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt; lia end]
  | exact FAK2
  | eassumption
  | first [ lazymatch goal with ZS : rw_cells bsegs m1 (il_S (ix_L X)) _ |- _ =>
              do 5 eexists; unfold izs_call_cells, izs_priv_cells;
              cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr ii_errmsg ii_imsgs nth Z.to_nat Pos.to_nat Z.ltb Z.sub]; ired; close_cells ZS end
          | lazymatch goal with ZS : izs _ bsegs m1 (ix_L X) _ |- _ =>
              revert ZS; unfold izs, izs_call_cells, izs_priv_cells; ired; let Z' := fresh "ZS" in intros Z'; exact Z' end ]
  | constructor; ired; [ unfold isA, isA_cells; cbn [Z_irep.win_addr ZG_irep.cp_addr]; ired;
                        try (lazymatch goal with EWB : is_window_blk _ = Some _ |- _ => rewrite EWB; cbn [Z_irep.win_addr] end);
                        lazymatch goal with GA : rw_cells bsegs m1 (il_As (ix_L X)) _ |- _ => close_cells GA end;
                        try apply Z_infl_c_pure.le4_swrap32
                      | first [ assumption
                              | lazymatch goal with GT : isT bsegs m1 _ _ |- _ =>
                                  let pd := fresh "padT" in let GTc := fresh "GTc" in destruct GT as (pd & GTc); exists pd; exact GTc end
                              | lazymatch goal with GT : rw_cells bsegs m1 (il_As (ix_L X) + 7160) _ |- _ => eexists; unfold isT_cells; ired; close_cells GT end ]
                      | gst | gst | gst
                      | first [ gst | unfold iwin; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end ]
                      | gst
                      | first [ assumption | unfold ilay_okA in *; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end | gst ] ]
  | assumption
  | assumption
  | unfold iout in *; first [ assumption | erewrite Z_infl_defs2.iout_bytes_ext; [eassumption| reflexivity] ]
  | assumption
  | lazymatch goal with CPA : agree_on (CP X) _ m |- _ =>
      apply (CP_agree_fr RT AF X Σ (ix_m0 X) m m1 _ XO HS HA CPA MU);
      let x := fresh "x" in let R := fresh "R" in
      maW_cases3 x R;
      first [ left; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt R; lia end
            | right; left; unfold ix_W; cbn [outside]; let O1 := fresh "O" in let O2 := fresh "O" in let O3 := fresh "O" in
              intros (O1 & O2 & O3 & _); first [apply O1; clear - R; lia| apply O2; clear - R; lia| apply O3; clear - R; lia]
            | right; right; clear - R; lia ] end
  | assumption ].

(** B's hc_W: the stack below the frame and the frame (568 bytes at B), the stream, the state's first 152 bytes *)
Definition osW (X : ictx) : list ivl :=
  [(ix_lo X, ix_spb X + 568); (il_S (ix_L X), il_S (ix_L X) + 112); (il_As (ix_L X), il_As (ix_L X) + 168)].

Section B_OS.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma osW_client : forall X Σ, ix_ok X -> IΣ RT X Σ -> wclient (osW X) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ XO (LV & FRS & SP0). pose proof (xo_stack _ XO) as XSt. pose proof (xo_state _ XO) as XAs. destruct (xo_sf _ XO) as (INf & F1 & F2). unfold osW.
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
  apply wclient_cons; [intros x Hx; right; right; right; left; exists (ix_sf X), (ix_sk X); rewrite FRS; unfold ix_frames; split; [right; exact INf| lia]|].
  apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (il_As (ix_L X)), ZI_SIZE. rewrite LV. split; [exact (proj2 (proj2 (proj2 XAs)))| lia].
Qed.

Definition PC_OS_F : Z := 0xa1524.
Definition PC_EL_SK : Z := 0xa1918.
Definition PC_EL_P0 : Z := 0xa1e24.

(** [B14         rows7] 1.4 loads &flags into a3 (                     ;                     ), 1.3.1 into a4: h13.
    at OS's join         (both crc paths): ra Fr, t4 the head's shadow index, a5 &mode, a3 &flags, s3 the flags'
    shadow address, s7 the have, s8 the hold *)
Definition OSF (X : ictx) (r1 : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h29 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3)
  /\ h15 q = wz (il_As (ix_L X) + 8) /\ h13 q = wz (il_As (ix_L X) + 28) /\ h19 q = wz (Z.shiftr (il_As (ix_L X) + 28) 3 + SHB)
  /\ h25 q = wz (ir_have r1) /\ h23 q = wz (ir_hold r1).

(** at EXLEN's two entries from OS (        FEXTRA off,         FEXTRA on): ra Fr, t4 the head's shadow index, a5
    &mode, t0 the bits, s7 the have, s8 the hold (B's hhome with the have in s7, plus t4) *)
Definition ELE (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h29 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3)
  /\ h15 q = wz (il_As (ix_L X) + 8) /\ h5 q = wz (ir_bits r) /\ h25 q = wz (ir_have r) /\ h23 q = wz (ir_hold r).

(** EXLEN's entries, row 7: my W5BD/AI/Zg_infl_a_exlenA's elB_skip0 / elB_on0, by exact (FINAL edition, unit-d's
           header-package ask; the OS x EXLEN fit ZzFitOsEl showed the conversion) *)
Lemma ELSK : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_EL_SK q ms -> ELE X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXLEN -> Zg_infl_defs.GZF (is_flags s) ->
  0 <= is_length s < 2^32 ->
  evt bsegs (fun ms' => IPOSTJ RT X Σ (arm_EXTRA (mkW (iset_mode s EXTRA) c r)) ms' /\ LINV X (wof (arm_EXTRA (mkW (iset_mode s EXTRA) c r)))) ms.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_exlenA.elB_skip0 RT AF). Qed.
Lemma ELON : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_EL_P0 q ms -> ELE X r q -> h12 q = zx32 (wz (is_flags s)) ->   (* a2: EXLEN's tail tests flags & 512 in it (       ) *)
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXLEN -> 0 <= is_length s < 2^32 ->
  Z.land (is_flags s) 1024 <> 0 -> ir_bits r < 16 ->
  evt bsegs (fun ms' => IPOSTJ RT X Σ (arm_EXLEN (mkW s c r)) ms' /\ LINV X (wof (arm_EXLEN (mkW s c r)))) ms.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_exlenA.elB_on0 RT AF). Qed.

(** the both lineage's bk_ok (Z_zriA) across a header mode change: bkmax is 1050 at every header mode *)
Lemma bk_ok_mode_hdr : forall s m, bk_ok s -> bkmax (is_mode s) = 1050 -> bkmax m = 1050 -> bk_ok (iset_mode s m).
Proof. intros s m (H1 & H2) E1 E2. unfold bk_ok. cbn [is_back is_mode iset_mode]. rewrite E2. rewrite E1 in H2. lia. Qed.

(**        : mode := EXLEN (16209 - 25,        ), INITBITS (t0 := 0, s8 := 0), and EXLEN's own FEXTRA test: off to
            (ELSK), on to         (ELON) *)
Lemma osB_fin : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_OS_F q ms -> OSF X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = OS -> 0 <= is_length s < 2^32 ->
  evt bsegs (fun ms' => IPOSTJ RT X Σ (arm_EXLEN (mkW (iset_mode s EXLEN) c (irset_bits (irset_hold r 0) 0))) ms'
                        /\ LINV X (wof (arm_EXLEN (mkW (iset_mode s EXLEN) c (irset_bits (irset_hold r 0) 0))))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP HM HLEN.
  pose proof XO as XO0.
  pose proof HP as (HPz & HBK).
  pose proof HPz as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POTH & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (GZF : Zg_infl_defs.GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  assert (GZ : 0 < is_flags s < 65536) by exact (proj1 GZF).
  apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POTH.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  apply (id : _ -> hide _) in RH.
  assert (REGS0 : REGS c (irset_bits (irset_hold r 0) 0)).
  { clear - HREGS. destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _ & Rin & Rli & Rlo).
    unfold REGS, HB. ired. change (2 ^ 0) with 1.
    split; [exact Rn|]. split; [exact Rh|]. split; [exact Rnh|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [lia|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  destruct HL as (m & -> & HMEM & HA). unfold OSF in HQ. hred_in HQ.
  destruct HQ as (E1 & E29 & E15 & E14 & E19 & E25 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  assert (EZ : bv_unsigned (zx32 (wz (is_flags s))) = is_flags s).
  { unfold zx32. rewrite (unsigned_lit (is_flags s)) by lia. rewrite Z.mod_small by lia. apply unsigned_lit. lia. }
  zhide.
  unfold PC_OS_F.
  zrun_to 0xa153c.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
  zstep. clear XOS XSEP.
  zrun_to 0xa155c.
  destruct (Z.eqb_spec (Z.land (is_flags s) 1024) 0) as [F0|F1].
  - (* FEXTRA off:         *)
    zstep. rewrite ?EZ, F0. if_true.
    rewrite (arm_EXLEN_skip_run (iset_mode s EXLEN) c (irset_bits (irset_hold r 0) 0) F0).
    eapply (ELSK X (iset_mode s EXLEN) c (irset_bits (irset_hold r 0) 0) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
    + eapply ILOOPh_intro; ired; try reflexivity; [ma_close_imem RT AF m c| exact (AM _ MU WM)].
    + unfold ELE; hred; repeat split; ireg.
    + exact XO0.
    + exact HS.
    + exact REGS0.
    + split; [| exact (bk_ok_mode_hdr s EXLEN HBK ltac:(rewrite HM; reflexivity) eq_refl)]. unfold hide in Pisr.
      eapply Zg_infl_defs.PATGz_step; [exact HPz| reflexivity| reflexivity| reflexivity| left; unfold EXLEN, FLAGS, HCRC; cbn; lia
        | right; right; exact GZF| exact P6| reflexivity..| exact Pisr].
    + reflexivity.
    + exact GZF.
    + exact HLEN.
  - (* FEXTRA on:           *)
    assert (L1024 : 0 <= Z.land (is_flags s) 1024 <= 1024).
    { split; [apply Z.land_nonneg; right; lia|]. rewrite (Zn_gzh_kit.land_pow2' (is_flags s) 10 1024) by (reflexivity || lia).
      destruct (Z.testbit (is_flags s) 10); lia. }
    zstep. rewrite ?EZ. br_false. zstep.
    eapply (ELON X (iset_mode s EXLEN) c (irset_bits (irset_hold r 0) 0) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
    + eapply ILOOPh_intro; ired; try reflexivity; [ma_close_imem RT AF m c| exact (AM _ MU WM)].
    + unfold ELE; hred; repeat split; ireg.
    + hred; cbn [is_flags iset_mode]; apply bv_eq; rewrite ?EZ; rewrite ?(unsigned_lit (is_flags s)) by lia; reflexivity.
    + exact XO0.
    + exact HS.
    + exact REGS0.
    + split; [| exact (bk_ok_mode_hdr s EXLEN HBK ltac:(rewrite HM; reflexivity) eq_refl)]. unfold hide in Pisr.
      eapply Zg_infl_defs.PATGz_step; [exact HPz| reflexivity| reflexivity| reflexivity| left; unfold EXLEN, FLAGS, HCRC; cbn; lia
        | right; right; exact GZF| exact P6| reflexivity..| exact Pisr].
    + reflexivity.
    + exact HLEN.
    + exact F1.
    + cbn. lia.
Qed.

(** past NEEDBITS 16, from         (the frame still r0's): sd a0,536(s1) makes it r's; state->head is NULL (PATGz);
    with the header crc on (flags & 512, wrap & 4), CRC2 of the hold into the fake frame's hbuf (        /        ,
    with B's UBSan bne at        ) and crc32 (                   ), check := that (       ); then the join         *)
Lemma osB_tail : forall X s c r0 r Σ q ms,
  ILOOPh RT X (mkW s c r0) Σ PC_OS_T q ms -> OSQ X r q -> pulled r0 r ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = OS -> 0 <= is_length s < 2^32 ->
  evt bsegs (fun ms' => IPOSTJ RT X Σ (arm_EXLEN (mkW (iset_mode (os_s1 s (ir_hold r)) EXLEN) c (irset_bits (irset_hold r 0) 0))) ms'
                        /\ LINV X (wof (arm_EXLEN (mkW (iset_mode (os_s1 s (ir_hold r)) EXLEN) c (irset_bits (irset_hold r 0) 0))))) ms.
Proof.
  intros X s c r0 r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ HPL0 XO HS HREGS HP HM HLEN.
  pose proof HP as (HPz & HBK).
  pose proof HPz as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POTH & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (GZ : Zg_infl_defs.GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64) by exact (Zg_infl_defs.REGS_hold64 c r HREGS).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (W4 : Z.land (is_wrap s) 4 = 4) by (destruct Pw as [E|E]; rewrite E; reflexivity).
  assert (WR : 0 <= is_wrap s < 2^8) by (destruct Pw as [E|E]; rewrite E; lia).
  pose proof (Zg_infl_defs.pulled_eqs r0 r HPL0) as (Qp & Ql & Qi & Qo & Qr).
  clear Pw P4 P5 PFB.
  pose proof XO as XO0. pose proof HREGS as HREGS0.
  destruct HL as (m & -> & HMEM & HA).
  unfold OSQ in HQ. hred_in HQ. destruct HQ as (E1 & E29 & E10 & E25 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  rewrite <- Qp, <- Ql, <- Qi, <- Qo, <- Qr in *.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POTH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (osW X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (osW X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (osW X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (osW_client X Σ XO HS)]. }
  assert (AM2 : forall m', munch ((ix_Fr X + 32, ix_Fr X + 36) :: osW X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' ((ix_Fr X + 32, ix_Fr X + 36) :: osW X) (ix_lo X) HA);
      [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_hb RT X Σ (osW X) XO HS (osW_client X Σ XO HS))]. }
  unfold osW in MU, AM, AM2.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  unfold os_s1, hcrc_on. rewrite W4. cbn [Z.eqb negb andb].
  zhide.
  unfold PC_OS_T.
  (*                       , the frame's next := r's *)
  zstep.
  (*        : the head pointer's shadow (t4 + SHB); state->head; &flags (a4); beqz a2: state->head is NULL *)
  zrun_to 0xa1420. zstep. rewrite Phd. if_true.
  (*        : the flags' shadow (s3); flags byte 1 & 2; a5 := &mode *)
  zrun_to 0xa1488.
  rd_subA GA 28%nat 1%nat 1%nat. zstep. clear RD.
  zstep. rewrite (Zn_gzh_kit.byte1_eq (is_flags s) 1 2 512) by (reflexivity || lia).
  zrun_to 0xa1494. zstep.
  destruct (Z.eqb_spec (Z.land (is_flags s) 512) 0) as [H0|H1]; cbn [negb andb].
  - (* no header crc: on to the join         *)
    if_true.
    eapply (osB_fin X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPh_intro; try reflexivity; [ma_close_imem RT AF m c| exact (AM _ MU WM)]
      | unfold OSF; hred; repeat split; ireg
      | exact XO0 | exact HS | exact HREGS0 | exact HP | exact HM | exact HLEN ].
  - (* the header crc:         the wrap's shadow, the wrap byte, wrap & 4 (beqz not taken) *)
    if_false.
    zrun_to 0xa14b0.
    rd_subA GA 16%nat 0%nat 1%nat. zstep. clear RD.
    zstep. zstep.
    rewrite zx8_litB by lia. rewrite (Z.mod_small (is_wrap s) (2^8)) by lia. rewrite W4.
    if_false.
    apply (id : _ -> hide _) in H1.
    hb_prep RT AF X Σ m XO HS HA.
    assert (LOWSH : shad (ix_Fr X) + 8 <= ix_lo X).
    { first [ clear - XSt XLay XFr SRF; lia
            | pose proof (af_sp0_win RT AF Σ m HA) as SPW; rewrite SP0 in SPW; clear - SPW SRF XSt XFr; unfold STACK_WIN in *; lia ]. }
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (FAKc : ifake X mc)
        by (eapply ifake_munch; [exact FAK| exact MU| exact WM|]; clear - XSt XLay XAs XNo XFr SRF FSS FSA LOWSH; maW_cases; lia) end.
    destruct FAKc as (FK1c & (hb & FHB) & FSH). unfold ifake_sh in FSH.
    lazymatch type of MU with munch ?W ?ma ?mb =>
      assert (MU2 : munch ((ix_Fr X + 32, ix_Fr X + 36) :: W) ma mb)
        by (apply (munch_weaken W); [intros x O; cbn [outside] in O; exact (proj2 O)| exact MU]) end.
    clear MU. rename MU2 into MU.
    apply (id : _ -> hide _) in FSS.
    repeat match goal with Hs : ?a + ?b <= shad (ix_Fr X) \/ _ |- _ =>
      lazymatch a with il_As _ => fail | _ => apply (id : _ -> hide _) in Hs end end.
    apply (id : _ -> hide _) in Pi.
    (*        : a0 := -1; a1 := the hbuf (slot 160); sb s8 (the hold's low byte); B's UBSan bne a1,a0 *)
    zstep. zstep. zstep. rewrite ?le1_wz_anyB. try mem_after_store.
    zstep. br_true.
    (*        : a0 := hold >> 8; s6 := &check; s5 := its shadow; a1 := the hbuf; sb a0,1(a1) *)
    zstep. zstep. zstep. zstep. zstep. rewrite ?le1_wz_anyB. try mem_after_store.
    (*        : check's shadow; s10 := t4; a0 := check; a2 := 2; jal crc32 *)
    zrun_to 0xa14f4.
    zstep. zstep. zstep. zstep.
    eapply evt_cut.
    { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
        lazymatch goal with H : rw_cells bsegs mc (ix_Fr X + 32) (C1 ?b0 :: C1 ?b1 :: ?rest) |- _ =>
          pose proof (hb_bytes2 mc (ix_Fr X + 32) b0 b1 rest H) as BY2;
          eapply (hb_crcA RT AF Σ X mc (is_check s) [b0; b1]);
          [ exact XO | exact HS | exact (AM2 mc MU WM) | assumption
          | first [assumption| exact STK| eapply stk_wmono'; [exact STK| exact WM]]
          | first [exact FSH| assumption]
          | exact BY2 | cbn; lia | lia ] end end. }
    cbv beta. intros ms2 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MUb & WMb & MI2 & STK2).
    rewrite ?EUB in MUb, STK2. rewrite (ret_pc_even 0xa1504) by lia.
    lazymatch type of MUb with munch _ ?mc _ => transport_after_call_fast bsegs mc m2 MUb WMb end. clear MUb WMb.
    lazymatch goal with |- context [crc32_upd ?k ?l] =>
      replace (crc32_upd k l) with (crc32_upd k [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])
        by (cbn [map]; rewrite !byte_wrap8B; reflexivity) end.
    (*        : check's shadow; sd a0,0(s6) (check := crc); ra := Fr, a5 := &mode, a4 := &flags, t4 := s10 *)
    zstep. zstep. if_true.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
    zstep. clear XOS XSEP.
    zrun_to PC_OS_F.
    lazymatch goal with H : rw_cells bsegs _ (ix_Fr X + 32) (C1 _ :: C1 _ :: _) |- _ => hb_merge_in H end.
    assert (EC : forall k l, icrc32_upd k l = crc32_upd k l) by reflexivity. rewrite !EC.
    assert (CKR : 0 <= crc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)] < 2^32).
    { apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.crc32_upd_range. intros b Hb. destruct Hb as [<-|[<-|[]]]; apply wrap8_rangeB. }
    eapply (osB_fin X (iset_check s (crc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])) c r Σ
              (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
    + eapply ILOOPh_intro; ired; try reflexivity; [| exact (AM2 _ MU WM)].
      (* A's inline close (       's cure): hide what the group transports do not read, move every group to m2, the
         window and the fake frame by lia over their own facts, then the exact close hk_closeB *)
      repeat match goal with Hs : hide (ix_Fr X + 64 <= _ \/ _) |- _ => unfold hide in Hs end.
      unfold hide in Pi.
      pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO].
      pose proof (xo_laysep _ XO) as XSEP.
      repeat match goal with Hs : _ <= shad (ix_Fr X) \/ _ |- _ => apply (id : _ -> hide _) in Hs end.
      destruct XFr as (XFr1 & XFr2 & XFr3 & XFr4 & XFr5 & XFr6 & XFr7). apply (id : _ -> hide _) in XFr4.
      destruct XSEP as (XSEP1 & XSEP2 & XSEP3). apply (id : _ -> hide _) in XSEP2. apply (id : _ -> hide _) in XSEP3.
      itr_groupsA MU WM.
      lazymatch goal with |- IMEM _ _ ?m1 =>
      lazymatch type of MU with munch ?W m m1 =>
        (* FINAL edition: with the header chain Required (via exlenA r2), itr_groupsA's own iwin row may already have
           carried GW to m1, so the manual transport runs only if GW is still at m *)
        (lazymatch type of GW with
         | iwin _ m1 _ _ => idtac
         | _ =>
        apply (iwin_munch bsegs m m1 (ix_L X) _ W) in GW; [| exact MU |];
        [| intros NEw; pose proof (Pwin NEw) as HASW; unfold iwsz; rewrite Pwb, ixP_wb; cbn [disjoint_from];
           repeat (match goal with |- _ /\ _ => split end); try exact I; try zsepA; try isep;
           pose proof (XFr7 HASW) as XFrW; assert (P2W : 0 <= 2 ^ ix_wb X) by (apply Z.pow_nonneg; lia);
           clear - XFrW P2W; lia ]
         end);
        assert (FAK2 : ifake X m1);
        [ eapply ifake_munch_hb; [exact FAK| exact MU| exact WM| | eexists; eassumption];
          unfold hide in XFr4; repeat match goal with Hs : hide (_ <= shad (ix_Fr X) \/ _) |- _ => unfold hide in Hs end;
          clear - XSt XLay XAs XNo XFr1 XFr2 XFr3 XFr4 XFr5 XFr6 SRF FSS FSA LOWSH; maW_cases; split; lia
        | hk_closeB RT AF X Σ m m1 MU WM XO HS HA FAK2 ]
      end end.
    + unfold OSF; hred; repeat split; ireg.
    + exact XO0.
    + exact HS.
    + exact HREGS0.
    + split; [| exact HBK]. unfold hide in Pisr.
      eapply Zg_infl_defs.PATGz_step; [exact HPz| reflexivity| reflexivity| reflexivity| left; cbn [is_mode iset_check]; rewrite HM; unfold OS, FLAGS, HCRC; lia
        | right; right; exact GZ| cbn [is_check iset_check]; exact CKR| reflexivity..| exact Pisr].
    + cbn [is_mode iset_check]. exact HM.
    + cbn [is_length iset_check]. exact HLEN.
Qed.

(** OS from its arm entry: osB_nb16, then the leave (out of input) or osB_tail *)
Lemma osB_core : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_OS x11 x12 ms ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = OS -> 0 <= is_length s < 2^32 ->
  evt bsegs (fun ms' => IPOSTJ RT X Σ (arm_OS (mkW s c r)) ms' /\ LINV X (wof (arm_OS (mkW s c r)))) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HREGS HP HM HLEN.
  eapply evt_cut; [exact (osB_nb16 RT AF X s c r Σ x11 x12 ms HL XO HS HREGS HP)|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
  2:{ rewrite (arm_OS_leave s c r _ EN). apply evt_done. split; [exact HLV|]. cbn [wof]. right; right.
      destruct (Zg_infl_defs.NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _).
      split; [eapply Zg_infl_defs.PATGz_pulled; [exact (proj1 HP)| exact HPL| intros E; rewrite HM in E; discriminate E]| exact (proj2 HP)]. }
  rewrite (arm_OS_run s c r r1 EN).
  destruct (Zg_infl_defs.NBG_run_facts c 16 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & HB16 & _).
  assert (HP1 : PATGz X (mkW s c r1)).
  { split; [eapply Zg_infl_defs.PATGz_pulled; [exact (proj1 HP)| exact HPL| intros E; rewrite HM in E; discriminate E]| exact (proj2 HP)]. }
  exact (osB_tail X s c r r1 Σ q1 ms1 HJ HQ1 HPL XO HS HREGS1 HP1 HM HLEN).
Qed.

(** OS at B's header-arm statement (W5BD/AI/Zg_infl_defsLA.arm_stmtzA); EXLEN's entries ELSK / ELON are the
    Section's named hypotheses until row 7 lands *)
Lemma arm_OS_okzB : forall flush, arm_stmtzA RT flush OS PC_OS arm_OS.
Proof.
  intros flush X [s c r] Σ x11 x12 ms _ HL XO HS HW HT HP HM. cbn [w_s] in HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  assert (HLEN : 0 <= is_length s < 2^32) by (destruct HCORE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H); exact H).
  exact (osB_core X s c r Σ x11 x12 ms HL XO HS HREGS HP HM HLEN).
Qed.

End B_OS.
