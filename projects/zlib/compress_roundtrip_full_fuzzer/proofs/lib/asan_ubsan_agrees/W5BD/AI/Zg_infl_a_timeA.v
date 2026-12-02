(* W5BD clone (                       ): W5BR/AI/Zg_infl_a_timeA.v md5                                  with W5BR -> W5BD (whole identifiers) *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BD twin (       ,           ;           s1 (a)):                    RENAME from                           md5                                  *)
(*                    (          s1 route (S)+(Z); unit-d's hdr17 list row 9, taken from               ): NEW.
   W5BD/AI/Zg_infl_a_timeA, inflate's TIME arm on RT-both's image (B), over             's n = 0-merged clones
   (pkg-w5bd-ai-r2).  Plan: A's live W5AD/AI/Zg_infl_a_timeA (d1c98217), step for step.  B's own template:
               's OS walk at B (w5b/kos2 Zg_infl_a_os0A / Zg_infl_a_osA), the same NEEDBITS loop and crc tail shape.
   -         PC_TIME: a1 := 31, s5 := have (a7), a0 := next (slot 536), s6 := a0; bits > 31 -> the             ,
     else           (TIME's NEEDBITS 32 entry: three moves into the loop head        );
   - the loop         (tmB_loop): bnez a7 (have) else the dry exit         (next := s6 + s5 into slot 536,
     bits := t0 + 8 s5, to the leave); the UBSan pointer check (add a4,a1,1; li a5,2; bgeu), the shadow check, the
     pull (                    ; hold s8 += byte << bits; a7 -= 1), bltu (old bits < 24) back, else        ;
   - the              (tmB_tail): the head's shadow, state->head NULL (PATGz); flags & 512 and wrap & 4: CRC4 of the
     hold into the fake frame's hbuf (        ..        , with B's three UBSan pointer tests) and crc32 (       ),
     check := that (       ); then the join        ;
   - the join         (tmB_fin): INITBITS, mode := OS (16209 - 26), then OS's NEEDBITS 16 entry        .
   TIME never writes the frame's next (slot 536) before OS's tail does, so the walk runs at B's K-level frame
   (Z_infl_c_kitA ILOOPk / IMEMK: the next slot free), as A's walk does; FLAGS's fall-through enters at         too
   (tmB_on0).  OS's entry at         at the K-level frame is my W5BD/AI/Zg_infl_a_osKA.os_on0K (over             's
   final row 8 texts).  FINAL edition: only RT / AF are Section premises. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_hbufA.   (* unit-d's row 1 *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_osKA.   (* OS's K-level entry os_on0K (with             's os0A / osA) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.R_cache_defs_x.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zg_crc32_ifaceB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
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

(*             's zrun_to (route (Z); ZRUN-snippet.v, as is) *)
Ltac zrun_to t :=
  let t' := eval vm_compute in t in
  repeat (lazymatch goal with
          | |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ _ _) => tryif constr_eq pc t' then fail else zstep
          | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_true | if_false ]
          end).

(** image-free helpers (A's W5AD/AI hcrcA zx8_litA, exlenA le1_wz_anyA / byte_wrap8A / wrap8_rangeA;             's
    B copies), under TIME's names until those rows land *)
Lemma tm_zx8_lit : forall z, 0 <= z < 2^64 -> bv_unsigned (zx8 (Z_to_bv 64 z)) = z mod 2^8.
Proof.
  intros z Hz. unfold zx8. rewrite (unsigned_lit z) by lia.
  pose proof (Z.mod_pos_bound z (2^8) ltac:(lia)). apply unsigned_lit. lia.
Qed.
Lemma tm_le1_wz : forall z, le1 (wz z) = [Z_to_bv 8 z].
Proof.
  intros z. unfold le1. cbn [Z_to_le_bytes]. f_equal. apply bv_eq. rewrite !Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  Z.div_mod_to_equations. lia.
Qed.
Lemma tm_byte_wrap8 : forall z, bv_unsigned (Z_to_bv 8 z) = wrap8 z.
Proof.
  intros z. rewrite Z_to_bv_unsigned. unfold wrap8, bv_wrap, bv_modulus. cbn [Z.of_N].
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity.
Qed.
Lemma tm_wrap8_range : forall z, 0 <= wrap8 z < 256.
Proof.
  intros z. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound z (2^8) ltac:(lia)). lia.
Qed.

(**             's hk_closeB (A's exlenA hk_close at B) at B's K-level frame: the close of IMEMK after the crc path's
    stores, the frame's next left as it is (the frame cells name it), B's 8 junk slots.  The caller has moved every
    group to m1, proved the fake frame as FAK2 and split XFr (XFr3 : Fr + 64 <= lo) *)
Ltac tm_hk_closeK RT AF X Σ m m1 MU WM XO HS HA FAK2 :=
  let gst := first [ assumption
                   | lazymatch goal with |- ?P _ _ _ _ => unfold P in *; ired; assumption end
                   | lazymatch goal with |- ?P _ => unfold P in *; ired; assumption end ] in
  apply IMEMK_intro; ired;
  [ lazymatch goal with |- iframeK _ ?r' _ => lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) ?cs |- _ =>
      lazymatch cs with context [il_NI _ + ir_next ?rr] =>
      exists (irset_next r' (ir_next rr)); do 7 eexists; split; [ired; repeat split; reflexivity | unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM] end end end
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

(** B's hc_W (            's osW): the stack below the frame and the frame (568 bytes at B), the stream, the state's
    first 152 bytes *)
Definition tmW (X : ictx) : list ivl :=
  [(ix_lo X, ix_spb X + 568); (il_S (ix_L X), il_S (ix_L X) + 112); (il_As (ix_L X), il_As (ix_L X) + 168)].

Definition PC_TM_P0 : Z := 0xa343c.
Definition PC_TM_L : Z := 0xa3448.
Definition PC_TM_P : Z := 0xa3474.
Definition PC_TM_T : Z := 0xa1604.
Definition PC_TM_F : Z := 0xa173c.

(** at TIME's NEEDBITS entry         (from TIME's own entry, and FLAGS's fall-through): ra Fr, t4 the head's shadow
    index; s6 / s5 / t0 the input pointer / have / bits (the dry exit reads them), a7 the have, s8 the hold *)
Definition TMP0 (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h29 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3)
  /\ h25 q = wz (il_NI (ix_L X) + ir_next r) /\ h26 q = wz (ir_have r) /\ h5 q = wz (ir_bits r)
  /\ h17 q = wz (ir_have r) /\ h23 q = wz (ir_hold r).

(** at the loop head        : as TMP0 at r0 for the dry exit's s6 / s5 / t0; a1 / a3 the input pointer, a5 the bits,
    a7 the have, s8 the hold *)
Definition TML (X : ictx) (r0 r : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h29 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3)
  /\ h25 q = wz (il_NI (ix_L X) + ir_next r0) /\ h26 q = wz (ir_have r0) /\ h5 q = wz (ir_bits r0)
  /\ h11 q = wz (il_NI (ix_L X) + ir_next r) /\ h13 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h15 q = wz (ir_bits r) /\ h17 q = wz (ir_have r) /\ h23 q = wz (ir_hold r).

(** at the              (both ways in): ra Fr, t4 the head's shadow index, a0 the input pointer, a7 the have, s8 the
    hold *)
Definition TMQ (X : ictx) (r1 : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h29 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3)
  /\ h10 q = wz (il_NI (ix_L X) + ir_next r1) /\ h17 q = wz (ir_have r1) /\ h23 q = wz (ir_hold r1).

(** at the join         (both crc paths): ra Fr, t4 the head's shadow index, a0 &mode, s10 the input pointer, s6 the
    have *)
Definition TMF (X : ictx) (r1 : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h29 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3)
  /\ h10 q = wz (il_As (ix_L X) + 8) /\ h22 q = wz (ir_have r1) /\ h26 q = wz (il_NI (ix_L X) + ir_next r1).

Section B_TIME.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma tmW_client : forall X Σ, ix_ok X -> IΣ RT X Σ -> wclient (tmW X) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ XO (LV & FRS & SP0). pose proof (xo_stack _ XO) as XSt. pose proof (xo_state _ XO) as XAs. destruct (xo_sf _ XO) as (INf & F1 & F2). unfold tmW.
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
  apply wclient_cons; [intros x Hx; right; right; right; left; exists (ix_sf X), (ix_sk X); rewrite FRS; unfold ix_frames; split; [right; exact INf| lia]|].
  apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (il_As (ix_L X)), ZI_SIZE. rewrite LV. split; [exact (proj2 (proj2 (proj2 XAs)))| lia].
Qed.

(** the both lineage's bk_ok (Z_zriA) across a header mode change: bkmax is 1050 at every header mode (            's
    bk_ok_mode_hdr) *)
Lemma bk_ok_mode_hdrT : forall s m, bk_ok s -> bkmax (is_mode s) = 1050 -> bkmax m = 1050 -> bk_ok (iset_mode s m).
Proof. intros s m (H1 & H2) E1 E2. unfold bk_ok. cbn [is_back is_mode iset_mode]. rewrite E2. rewrite E1 in H2. lia. Qed.

(** TIME's NEEDBITS 32 loop (       ):             's osB_loop with B's TIME registers, the bound 24 (li a6,24), the
    K-level frame, and its exit to         *)
Lemma tmB_loop : forall f X s c r0 r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_TM_L q ms -> TML X r0 r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> pulled r0 r -> 0 <= ir_have r0 < 2^31 -> 0 <= ir_bits r0 ->
  PATGz X (mkW s c r) -> is_mode s = TIME ->
  ir_bits r < 32 -> 32 <= ir_bits r + 8 * Z.of_nat f ->
  evt bsegs (NBGk RT X Σ s c (NEEDBITS_k f 32 (mkW s c r)) PC_TM_T (TMQ X)) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HPL0 HAV0 HB0 HP HM HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  pose proof HP as (HPz & HBK).
  pose proof HPz as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POTH & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  destruct HL as (m & -> & HMEM & HA). unfold TML in HQ. hred_in HQ.
  destruct HQ as (E1 & E29 & E26 & E20 & E5 & E11 & E13 & E15 & E17 & E23). subst. hred.
  pose proof HMEM as ((r0f & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  pose proof (Zg_infl_defs.pulled_cursor r0 r HPL0) as (PC1 & PC2 & PC3 & PC4 & PC5).
  assert (HAV : ir_have r < 2^31) by lia.
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_TM_L.
  zstep. br_cases K2.
  2:{
    assert (H0 : ir_have r = 0) by lia.
    rewrite (Zg_infl_defs.NB_dry f 32 s c r) by lia.
    zrun_to PC_LEAVE.
    rewrite ?(stub_zx32 (ir_have r0)) in FRM by lia. rewrite ?(stub_shl3 (ir_have r0)) in FRM. rewrite ?(stub_shl3 (ir_have r0)).
    rewrite ?(R_cache_defs_x.shl32_shr32 (ir_have r0)) in FRM by lia. rewrite ?(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_tabA.shl32_shr32 (ir_have r0)) in FRM by lia.
    unfold hide in RH.
    apply evt_done. right. exists r. split; [reflexivity|].
    replace (il_NI (ix_L X) + ir_next r0 + ir_have r0) with (il_NI (ix_L X) + ir_next r) in FRM by lia.
    eapply ILEAVE_intro; ired; try reflexivity; [ireg .. | | exact (AM _ MU WM)].
    lv_close_imeml RT AF m c.
    all: ireg. }

  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
  pose proof (pulled_trans r0 r (pullr c r) HB0 HPL0 HPL1) as HPL01.
  apply (id : _ -> hide _) in RH.
  zrun_to 0xa346c. br_true. zrun_to 0xa346c.   (* the UBSan pointer check         (bgeu a4,a5 with a5 = 2): br_true *)
  destruct (xo_nich _ XO) as (p & k & INp & Hp1 & Hp2 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m p k HA ltac:(rewrite LV; exact INp))) as ACC.
  destruct (ACC (il_NI (ix_L X) + ir_next r - p) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (p + (il_NI (ix_L X) + ir_next r - p)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  pose proof (u8ro_read bsegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  zstep. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (PULL : forall y15 y16 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_TM_P) fc rv mm ro)) end).
  { intros y15 y16. unfold PC_TM_P. pose proof IN as INu. unfold iin in INu.
    pose proof (u8ro_read bsegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) INu (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD. clear INu.
    zstep. clear RD. zrun_to 0xa3498. rewrite <- Pin. rewrite !pull_shift by lia. rewrite ?swrap32_small by lia.
    zstep. br_cases K3.
    *
      rewrite (Zg_infl_defs.NB_pull f 32 s c r) by lia. unfold hide in RH.
      assert (HB1 : ir_bits (pullr c r) < 32) by (rewrite E6; lia).
      assert (HP1 : PATGz X (mkW s c (pullr c r))).
      { split; [| exact HBK]. eapply Zg_infl_defs.PATGz_pulled; [exact HPz| exact HPL1| intros EF; rewrite HM in EF; discriminate EF]. }
      eapply (IH X s c r0 (pullr c r) Σ);
                 [ eapply ILOOPk_intro; try reflexivity; [eapply IMEMK_regs; [exact HMEM| symmetry; assumption..]| exact HA]
                 | unfold TML; hred; rewrite E1, E2, E5, E6; repeat split; ireg
                 | exact XO | exact HS | exact HREGS1 | exact HPL01 | exact HAV0 | exact HB0
                 | exact HP1 | exact HM
                 | exact HB1 | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
    *
      rewrite (Zg_infl_defs.NB_pull f 32 s c r) by lia. rewrite (Zg_infl_defs.NB_done f 32 s c (pullr c r)) by (rewrite E6; lia).
      zstep. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|].
      split; [eapply ILOOPk_intro; try reflexivity; [eapply IMEMK_regs; [exact HMEM| symmetry; assumption..]| exact HA]|].
      unfold hide in RH. unfold TMQ. hred. rewrite ?E1, ?E2, ?E5, ?E6. repeat split; ireg. }
  zstep. destruct SHOK as [G0 | (Gb1 & Gb2)].
  - rewrite G0. if_false. apply PULL.
  - ifT. zstep. zstep.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply PULL.
Qed.

(** from TIME's NEEDBITS entry        : a1 := s6, a5 := t0, a3 := s6, then tmB_loop *)
Lemma tmB_lp0 : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_TM_P0 q ms -> TMP0 X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = TIME -> ir_bits r < 32 ->
  evt bsegs (NBGk RT X Σ s c (NEEDBITS 32 (mkW s c r)) PC_TM_T (TMQ X)) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP HM HB.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (HPz & HBK).
  pose proof HPz as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & _).
  cbn [w_s w_c w_r Z_infl_defs.ix_input Z_infl_defs.ix_hasw ixP] in Pin, Pin1.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  destruct HL as (m & -> & HMEM & HA). unfold TMP0 in HQ. hred_in HQ.
  destruct HQ as (E1 & E29 & E26 & E20 & E5 & E17 & E23). subst. hred.
  unfold PC_TM_P0.
  zrun_to PC_TM_L.
  rewrite Zg_infl_defs.NB_top.
  eapply (tmB_loop 8%nat X s c r r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
    [ eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA]
    | unfold TML; hred; repeat split; reflexivity
    | exact XO | exact HS | exact HREGS | exact (pulled_refl r Rh (conj RB RH)) | lia | lia | exact HP | exact HM | lia
    | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

(** TIME from its arm entry        : bits > 31 go straight to the             , else (         ) tmB_lp0 *)
Lemma tmB_nb32 : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_TIME x11 x12 ms ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = TIME ->
  evt bsegs (NBGk RT X Σ s c (NEEDBITS 32 (mkW s c r)) PC_TM_T (TMQ X)) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HREGS HP HM.
  unfold arm_entry in HL. destruct HL as (x6 & x7 & x13 & x14 & x16 & x19 & x20 & x25 & x22 & x28 & x30 & x31 & F & fc & m & -> & HMEM & HA). cbn [w_s w_c w_r] in *.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (HPz & HBK).
  pose proof HPz as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & _).
  cbn [w_s w_c w_r Z_infl_defs.ix_input Z_infl_defs.ix_hasw ixP] in Pin, Pin1.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  apply (id : _ -> hide _) in RH.
  zhide. unfold PC_TIME.
  zstep. zstep. zstep. zstep. zstep. br_cases K; rewrite ?unsigned_lit in K by lia.
  - (* bits > 31: the              at once *)
    rewrite (Zg_infl_defs.NB_top), (Zg_infl_defs.NB_done 8 32 s c r) by lia.
    apply evt_done. left. eexists r, _. split; [reflexivity|].
    split; [eapply ILOOPk_intro; try reflexivity; [exact (IMEMK_of_IMEM _ _ _ HMEM)| exact HA]|].
    unfold TMQ. hred. repeat split; reflexivity.
  - (* bits <= 31:          , tmB_lp0 *)
    zstep. unfold hide in RH.
    eapply (tmB_lp0 X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPk_intro; try reflexivity; [exact (IMEMK_of_IMEM _ _ _ HMEM)| exact HA]
      | unfold TMP0; hred; repeat split; reflexivity
      | exact XO | exact HS | exact HREGS | exact HP | exact HM | lia ].
Qed.

(**        : mode's shadow, INITBITS (t1 := 0, s8 := 0), mode := OS (16209 - 26,        ), s7 := s6, a0 := s10, then
    OS's NEEDBITS 16 entry         (osKA's os_on0K) *)
Lemma tmB_fin : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_TM_F q ms -> TMF X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = TIME -> 0 <= is_length s < 2^32 ->
  evt bsegs (fun ms' => IPOSTJ RT X Σ (arm_OS (mkW (iset_mode s OS) c (irset_bits (irset_hold r 0) 0))) ms'
                        /\ LINV X (wof (arm_OS (mkW (iset_mode s OS) c (irset_bits (irset_hold r 0) 0))))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP HM HLEN.
  pose proof XO as XO0.
  pose proof HP as (HPz & HBK).
  pose proof HPz as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POTH & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (GZF : Zg_infl_defs.GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POTH.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  apply (id : _ -> hide _) in RH.
  assert (REGS0 : REGS c (irset_bits (irset_hold r 0) 0)).
  { clear - HREGS. destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _ & Rin & Rli & Rlo).
    unfold REGS, HB. ired. change (2 ^ 0) with 1.
    split; [exact Rn|]. split; [exact Rh|]. split; [exact Rnh|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [lia|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  destruct HL as (m & -> & HMEM & HA). unfold TMF in HQ. hred_in HQ.
  destruct HQ as (E1 & E29 & E10 & E22 & E26). subst. hred.
  pose proof HMEM as ((r0f & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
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
  zhide.
  unfold PC_TM_F.
  zrun_to 0xa175c.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
  zstep. clear XOS XSEP.
  zrun_to 0xa1768.
  eapply (os_on0K RT AF X (iset_mode s OS) c (irset_bits (irset_hold r 0) 0) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
  + eapply ILOOPk_intro; ired; try reflexivity; [ma_close_imemk RT AF m c| exact (AM _ MU WM)].
  + unfold OSP0; hred; repeat split; ireg.
  + exact XO0.
  + exact HS.
  + exact REGS0.
  + split; [| exact (bk_ok_mode_hdrT s OS HBK ltac:(rewrite HM; reflexivity) eq_refl)]. unfold hide in Pisr.
    eapply Zg_infl_defs.PATGz_step; [exact HPz| reflexivity| reflexivity| reflexivity| left; unfold OS, FLAGS, HCRC; cbn; lia
      | right; right; exact GZF| exact P6| reflexivity..| exact Pisr].
  + reflexivity.
  + exact HLEN.
  + cbn. lia.
Qed.

(** past NEEDBITS 32, from         (the K-level frame): the head pointer's shadow; state->head is NULL (PATGz); with the
    header crc on (flags & 512, wrap & 4), CRC4 of the hold into the fake frame's hbuf (        /         /         /
           , with B's UBSan tests at         /         /        ) and crc32 (                   ), check := that
    (       ); then the join         *)
Lemma tmB_tail : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_TM_T q ms -> TMQ X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = TIME -> 0 <= is_length s < 2^32 ->
  evt bsegs (fun ms' => IPOSTJ RT X Σ (arm_OS (mkW (iset_mode (tm_s1 s (ir_hold r)) OS) c (irset_bits (irset_hold r 0) 0))) ms'
                        /\ LINV X (wof (arm_OS (mkW (iset_mode (tm_s1 s (ir_hold r)) OS) c (irset_bits (irset_hold r 0) 0))))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP HM HLEN.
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
  clear Pw P4 P5 PFB.
  pose proof XO as XO0. pose proof HREGS as HREGS0.
  destruct HL as (m & -> & HMEM & HA).
  unfold TMQ in HQ. hred_in HQ. destruct HQ as (E1 & E29 & E10 & E17 & E23). subst. hred.
  pose proof HMEM as ((r0f & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POTH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (tmW X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (tmW X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (tmW X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (tmW_client X Σ XO HS)]. }
  assert (AM2 : forall m', munch ((ix_Fr X + 32, ix_Fr X + 36) :: tmW X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' ((ix_Fr X + 32, ix_Fr X + 36) :: tmW X) (ix_lo X) HA);
      [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_hb RT X Σ (tmW X) XO HS (tmW_client X Σ XO HS))]. }
  unfold tmW in MU, AM, AM2.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  unfold tm_s1, hcrc_on. rewrite W4. cbn [Z.eqb negb andb].
  zhide.
  unfold PC_TM_T.
  (*        : the head pointer's shadow (t4 + SHB); s10 := a0; state->head; a0 / a3 / a4 := &mode / &flags / &wrap;
     s6 := have; beqz a1: state->head is NULL *)
  zrun_to 0xa1630. zstep. rewrite Phd. if_true.
  (*        : the flags' shadow; flags byte 1 & 2 *)
  zrun_to 0xa167c.
  rd_subA GA 28%nat 1%nat 1%nat. zstep. clear RD.
  zstep. rewrite (Zn_gzh_kit.byte1_eq (is_flags s) 1 2 512) by (reflexivity || lia).
  zstep.
  destruct (Z.eqb_spec (Z.land (is_flags s) 512) 0) as [H0|H1]; cbn [negb andb].
  - (* no header crc: on to the join         *)
    if_true.
    eapply (tmB_fin X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA]
      | unfold TMF; hred; repeat split; ireg
      | exact XO0 | exact HS | exact HREGS0 | exact HP | exact HM | exact HLEN ].
  - (* the header crc:         the wrap's shadow, the wrap byte, wrap & 4 (beqz not taken) *)
    if_false.
    zrun_to 0xa169c.
    rd_subA GA 16%nat 0%nat 1%nat. zstep. clear RD.
    zstep. zstep.
    rewrite tm_zx8_lit by lia. rewrite (Z.mod_small (is_wrap s) (2^8)) by lia. rewrite W4.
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
    (*        : a0 := -1; a1 := the hbuf (slot 160); sb s8 (the hold's byte 0); B's UBSan bne a1,a0 *)
    zstep. zstep. zstep. rewrite ?tm_le1_wz. try mem_after_store.
    zstep. br_true.
    (*        : a0 := hold >> 8; a1 := -3; a2 := the hbuf; sb a0,1(a2); B's UBSan bgeu a1,a2 *)
    zstep. zstep. zstep. zstep. rewrite ?tm_le1_wz. try mem_after_store.
    zstep. br_true.
    (*        : a0 := hold >> 16; a1 := -4; a2 := the hbuf; sb a0,2(a2); B's UBSan bgeu a1,a2 *)
    zstep. zstep. zstep. zstep. rewrite ?tm_le1_wz. try mem_after_store.
    zstep. br_true.
    (*        : a0 := hold >> 24; s5 := &check; s3 := its shadow address; a1 := the hbuf; sb a0,3(a1) *)
    zstep. zstep. zstep. zstep. zstep. rewrite ?tm_le1_wz. try mem_after_store.
    (*        : check's shadow; s7 := t4; a0 := check; a2 := 4; jal crc32 *)
    zrun_to 0xa1714.
    zstep. zstep. zstep.
    eapply evt_cut.
    { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
        lazymatch goal with H : rw_cells bsegs mc (ix_Fr X + 32) (C1 ?b0 :: C1 ?b1 :: C1 ?b2 :: C1 ?b3 :: ?rest) |- _ =>
          pose proof (hb_bytes4 mc (ix_Fr X + 32) b0 b1 b2 b3 rest H) as BY4;
          eapply (hb_crcA RT AF Σ X mc (is_check s) [b0; b1; b2; b3]);
          [ exact XO | exact HS | exact (AM2 mc MU WM) | assumption
          | first [assumption| exact STK| eapply stk_wmono'; [exact STK| exact WM]]
          | first [exact FSH| assumption]
          | exact BY4 | cbn; lia | lia ] end end. }
    cbv beta. intros ms2 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MUb & WMb & MI2 & STK2).
    rewrite ?EUB in MUb, STK2. rewrite (ret_pc_even 0xa1720) by lia.
    lazymatch type of MUb with munch _ ?mc _ => transport_after_call_fast bsegs mc m2 MUb WMb end. clear MUb WMb.
    (* the crc as the model's wrap8 list, by a rewrite (never by conversion) *)
    lazymatch goal with |- context [crc32_upd ?k ?l] =>
      replace (crc32_upd k l) with (crc32_upd k [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8); wrap8 (Z.shiftr (ir_hold r) 16); wrap8 (Z.shiftr (ir_hold r) 24)])
        by (cbn [map]; rewrite !tm_byte_wrap8; reflexivity) end.
    (*        : check's shadow; sd a0,0(s5) (check := crc); ra := Fr, a0 := &mode, t4 := s7 *)
    zstep. zstep. if_true.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
    zstep. clear XOS XSEP.
    zrun_to PC_TM_F.
    lazymatch goal with H : rw_cells bsegs _ (ix_Fr X + 32) (C1 _ :: C1 _ :: _) |- _ => hb_merge_in H end.
    assert (EC : forall k l, icrc32_upd k l = crc32_upd k l) by reflexivity. rewrite !EC.
    assert (CKR : 0 <= crc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8); wrap8 (Z.shiftr (ir_hold r) 16); wrap8 (Z.shiftr (ir_hold r) 24)] < 2^32).
    { apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.crc32_upd_range. intros b Hb. destruct Hb as [<-|[<-|[<-|[<-|[]]]]]; apply tm_wrap8_range. }
    eapply (tmB_fin X (iset_check s (crc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8); wrap8 (Z.shiftr (ir_hold r) 16); wrap8 (Z.shiftr (ir_hold r) 24)])) c r Σ
              (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
    + eapply ILOOPk_intro; ired; try reflexivity; [| exact (AM2 _ MU WM)].
      (* A's inline close (       's cure): hide what the group transports do not read, move every group to m2, the
         window and the fake frame by lia over their own facts, then the K-level close tm_hk_closeK *)
      repeat match goal with Hs : hide (ix_Fr X + 64 <= _ \/ _) |- _ => unfold hide in Hs end.
      unfold hide in Pi.
      pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO].
      pose proof (xo_laysep _ XO) as XSEP.
      repeat match goal with Hs : _ <= shad (ix_Fr X) \/ _ |- _ => apply (id : _ -> hide _) in Hs end.
      destruct XFr as (XFr1 & XFr2 & XFr3 & XFr4 & XFr5 & XFr6 & XFr7). apply (id : _ -> hide _) in XFr4.
      destruct XSEP as (XSEP1 & XSEP2 & XSEP3). apply (id : _ -> hide _) in XSEP2. apply (id : _ -> hide _) in XSEP3.
      itr_groupsA MU WM.
      lazymatch goal with |- IMEMK _ _ ?m1 =>
      lazymatch type of MU with munch ?W m m1 =>
        apply (iwin_munch bsegs m m1 (ix_L X) _ W) in GW; [| exact MU |];
        [| intros NEw; pose proof (Pwin NEw) as HASW; unfold iwsz; rewrite Pwb, ixP_wb; cbn [disjoint_from];
           repeat (match goal with |- _ /\ _ => split end); try exact I; try zsepA; try isep;
           pose proof (XFr7 HASW) as XFrW; assert (P2W : 0 <= 2 ^ ix_wb X) by (apply Z.pow_nonneg; lia);
           clear - XFrW P2W; lia ];
        assert (FAK2 : ifake X m1);
        [ eapply ifake_munch_hb; [exact FAK| exact MU| exact WM| | eexists; eassumption];
          unfold hide in XFr4; repeat match goal with Hs : hide (_ <= shad (ix_Fr X) \/ _) |- _ => unfold hide in Hs end;
          clear - XSt XLay XAs XNo XFr1 XFr2 XFr3 XFr4 XFr5 XFr6 SRF FSS FSA LOWSH; maW_cases; split; lia
        | tm_hk_closeK RT AF X Σ m m1 MU WM XO HS HA FAK2 ]
      end end.
    + unfold TMF; hred; repeat split; ireg.
    + exact XO0.
    + exact HS.
    + exact HREGS0.
    + split; [| exact HBK]. unfold hide in Pisr.
      eapply Zg_infl_defs.PATGz_step; [exact HPz| reflexivity| reflexivity| reflexivity| left; cbn [is_mode iset_check]; rewrite HM; unfold TIME, FLAGS, HCRC; lia
        | right; right; exact GZ| cbn [is_check iset_check]; exact CKR| reflexivity..| exact Pisr].
    + cbn [is_mode iset_check]. exact HM.
    + cbn [is_length iset_check]. exact HLEN.
Qed.

(** TIME from its NEEDBITS entry         (FLAGS's fall-through): tmB_lp0, then the leave (out of input) or tmB_tail *)
Lemma tmB_on0 : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_TM_P0 q ms -> TMP0 X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = TIME -> 0 <= is_length s < 2^32 -> ir_bits r < 32 ->
  evt bsegs (fun ms' => IPOSTJ RT X Σ (arm_TIME (mkW s c r)) ms' /\ LINV X (wof (arm_TIME (mkW s c r)))) ms.
Proof.
  intros X s c r Σ q ms HL HQ XO HS HREGS HP HM HLEN HB.
  eapply evt_cut; [exact (tmB_lp0 X s c r Σ q ms HL HQ XO HS HREGS HP HM HB)|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
  2:{ rewrite (arm_TIME_leave s c r _ EN). apply evt_done. split; [exact HLV|]. cbn [wof]. right; right.
      destruct (Zg_infl_defs.NBG_leave_facts c 32 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _).
      split; [eapply Zg_infl_defs.PATGz_pulled; [exact (proj1 HP)| exact HPL| intros E; rewrite HM in E; discriminate E]| exact (proj2 HP)]. }
  rewrite (arm_TIME_run s c r r1 EN).
  destruct (Zg_infl_defs.NBG_run_facts c 32 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & HB32 & _).
  assert (HP1 : PATGz X (mkW s c r1)).
  { split; [eapply Zg_infl_defs.PATGz_pulled; [exact (proj1 HP)| exact HPL| intros E; rewrite HM in E; discriminate E]| exact (proj2 HP)]. }
  exact (tmB_tail X s c r1 Σ q1 ms1 HJ HQ1 XO HS HREGS1 HP1 HM HLEN).
Qed.

(** TIME from its arm entry: tmB_nb32, then the leave (out of input) or tmB_tail *)
Lemma tmB_core : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_TIME x11 x12 ms ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = TIME -> 0 <= is_length s < 2^32 ->
  evt bsegs (fun ms' => IPOSTJ RT X Σ (arm_TIME (mkW s c r)) ms' /\ LINV X (wof (arm_TIME (mkW s c r)))) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HREGS HP HM HLEN.
  eapply evt_cut; [exact (tmB_nb32 X s c r Σ x11 x12 ms HL XO HS HREGS HP HM)|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
  2:{ rewrite (arm_TIME_leave s c r _ EN). apply evt_done. split; [exact HLV|]. cbn [wof]. right; right.
      destruct (Zg_infl_defs.NBG_leave_facts c 32 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _).
      split; [eapply Zg_infl_defs.PATGz_pulled; [exact (proj1 HP)| exact HPL| intros E; rewrite HM in E; discriminate E]| exact (proj2 HP)]. }
  rewrite (arm_TIME_run s c r r1 EN).
  destruct (Zg_infl_defs.NBG_run_facts c 32 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & HB32 & _).
  assert (HP1 : PATGz X (mkW s c r1)).
  { split; [eapply Zg_infl_defs.PATGz_pulled; [exact (proj1 HP)| exact HPL| intros E; rewrite HM in E; discriminate E]| exact (proj2 HP)]. }
  exact (tmB_tail X s c r1 Σ q1 ms1 HJ HQ1 XO HS HREGS1 HP1 HM HLEN).
Qed.

(** TIME at B's header-arm statement (W5BD/AI/Zg_infl_defsLA.arm_stmtzA), A's name *)
Lemma arm_TIME_okzA : forall flush, arm_stmtzA RT flush TIME PC_TIME arm_TIME.
Proof.
  intros flush X [s c r] Σ x11 x12 ms _ HL XO HS HW HT HP HM. cbn [w_s] in HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  assert (HLEN : 0 <= is_length s < 2^32) by (destruct HCORE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H); exact H).
  exact (tmB_core X s c r Σ x11 x12 ms HL XO HS HREGS HP HM HLEN).
Qed.

End B_TIME.
