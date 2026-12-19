
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzUW.UW_DReset — deflateResetKeep and deflateReset at any wrap on gzio_fuzzer's UBSan image (U-B2 row 12; t1-uncompress)

    The plain lineage's GzW/DReset on the U kit: submission 4's [U.Z_dreset.deflateResetKeep_spec] and
    [U.Zg_dresetG.deflateResetG_spec] take [0 <= ds_wrap s <= 1]; these walks take every wrap the code meets:
    - a negative wrap (deflate(Z_FINISH) leaves -wrap) is negated first ([rk_wrap]), behind UBSan's negation
      overflow check;
    - at wrap 2 the status is GZIP_STATE (57) and strm->adler = crc32(0, Z_NULL, 0) (GzUW/UCrc_kit's
      [crc32_null_stmtU], a section hypothesis; UCrc_top.crc32_null_specU proves it).
    UBSan's traps in deflateResetKeep go to 0x1f618; each guard branch is decided false. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zlib_iface Z_dview Z_drep Z_dkit Z_trees_iface Z_adler32 F_memset
  Z_dinit_kit Z_ukit Zg_cfgtab.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib
  FillWinModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UCrc_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* The model at any wrap (GzW/DReset's)                                      *)
(* ------------------------------------------------------------------------- *)

(** deflateResetKeep's first move on the wrap: a negative one (left by deflate(Z_FINISH)) is negated *)
Definition rk_wrap (s : deflate_state) : deflate_state := if ds_wrap s <? 0 then set_wrap s (- ds_wrap s) else s.

Lemma rk_wrap_range : forall s, - 2 <= ds_wrap s <= 2 -> 0 <= ds_wrap (rk_wrap s) <= 2.
Proof. intros s H. unfold rk_wrap. destruct (Z.ltb_spec (ds_wrap s) 0); dsred; lia. Qed.

(** strm->adler after the reset: crc32's initial value at wrap 2, adler32's otherwise *)
Definition rk_adler (s : deflate_state) : Z := if ds_wrap (rk_wrap s) =? 2 then 0 else 1.

Definition Z_DRESETKEEPU : Z := (symaddr Symbols.Ubsan.s_deflateResetKeep).
Definition Z_DRESETU : Z := (symaddr Symbols.Ubsan.s_deflateReset).
Definition Z_DRK_TRAP : Z := (symaddr (Symbols.Ubsan.s_deflateResetKeep + 0x184)%Z).

Lemma state_check_cases : forall d, deflateStateCheck d = false ->
  let st := ds_status d in st = 42 \/ st = 57 \/ st = 69 \/ st = 73 \/ st = 91 \/ st = 103 \/ st = 113 \/ st = 666.
Proof.
  intros d H. unfold deflateStateCheck in H. apply negb_false_iff in H. cbv zeta.
  unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE, FINISH_STATE in H.
  repeat (apply orb_true_iff in H; destruct H as [H|H]); apply Z.eqb_eq in H; lia.
Qed.

Definition zs_rawU (As ni ai ti no ao to : Z) (p1 p2 : list byte) (msg opq dt : word) (p3 : list byte) (adl resv : word)
    : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 msg; C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 opq; C4 dt; CB 4 p3;
                                    C8 adl; C8 resv].

(** the wrap tests the reset's model makes ([W =? 2]), decided by the branch's hypotheses *)
Ltac rk_norm :=
  repeat match goal with |- context [?x =? 2] =>
    first [ replace (x =? 2) with true by (symmetry; apply Z.eqb_eq; lia)
          | replace (x =? 2) with false by (symmetry; apply Z.eqb_neq; lia) ] end;
  unfold INIT_STATE, GZIP_STATE.

(** deflateReset's stores over two C4 cells / into a zero C8 (U/Z_dreset's) *)
Ltac merge44 H k :=
  lazymatch type of H with rw_cells ?segs ?m ?A ?cs =>
    let pre := eval cbv beta iota delta [firstn] in (firstn k cs) in
    let rest := eval cbv beta iota delta [skipn] in (skipn k cs) in
    lazymatch rest with C4 ?a :: C4 ?b :: ?post =>
      let H' := fresh in pose proof (cells_merge44 m A pre a b post H) as H'; cbn [app] in H'; clear H; rename H' into H end end.
Ltac split8 H k :=
  lazymatch type of H with rw_cells ?segs ?m ?A ?cs =>
    let pre := eval cbv beta iota delta [firstn] in (firstn k cs) in
    let rest := eval cbv beta iota delta [skipn] in (skipn k cs) in
    lazymatch rest with C8 (Z_to_bv 64 0) :: ?post =>
      let H' := fresh in pose proof (cells_split8_0 m A pre post H) as H'; cbn [app] in H'; clear H; rename H' into H end end.

(* 1.4: deflateResetKeep also resets part of the match state after _tr_init (block_start := strstart read as an
   unsigned word, match_length := prev_length := 2, match_available := lookahead := 0) and clears gzhead.
   lm_init (deflateReset) overwrites every one of those fields, so LM (RK1 s) = LM (tr_init (RK0 s)). *)
Definition rk1_fields (x : deflate_state) : deflate_state :=
  set_prev_length (set_lookahead (set_match_available (set_match_length (set_block_start x (ds_strstart x mod 2 ^ 32)) 2) 0) 0) 2.
Definition RK1 (s : deflate_state) : deflate_state := rk1_fields (tr_init (RK0 s)).

Lemma LM_rk1_fields : forall x, LM (rk1_fields x) = LM x.
Proof. intros x. destruct x. reflexivity. Qed.

Lemma LM_RK1 : forall s, LM (RK1 s) = LM (tr_init (RK0 s)).
Proof. intros s. apply LM_rk1_fields. Qed.

Lemma tr_init_matches : forall x, ds_matches (tr_init x) = 0.
Proof. intros x. reflexivity. Qed.

(* 1.4: deflateResetKeep keeps s->matches across _tr_init when the level is 0 (a pending slide_hash or hash clear
   for deflateParams; deflate_stored sets it), and zeroes it otherwise. The model's tr_init zeroes it, so
   [deflateResetKeep_any] leaves the matches field open ([set_matches _ k]); lm_init (deflateReset, 1.4) zeroes
   matches again, so deflateReset's result is the model's at every k. *)
Lemma set_matches_id : forall y k, ds_matches y = 0 -> set_matches (set_matches y k) 0 = y.
Proof. intros y k H. destruct y. cbn in H. subst. reflexivity. Qed.

Lemma LM_RK1m : forall x k, LM (tr_init (RK0 x)) = LM (set_matches (set_matches (RK1 x) k) 0).
Proof. intros x k. rewrite set_matches_id by reflexivity. symmetry. apply LM_RK1. Qed.

(** The array-length facts through the reset's setters, by cases on the record.  The same steps inside the walks
    below (a case split on [dlens] in their large contexts) cost the kernel minutes at Qed; as lemmas they cost
    nothing. *)
Lemma dlens_set_wrap : forall s v, dlens s -> dlens (set_wrap s v).
Proof. intros s v H. destruct s. destruct H. constructor; cbn in *; assumption. Qed.

Lemma dlens_RK0 : forall s, dlens s -> dlens (RK0 s).
Proof. intros s H. destruct s. destruct H. constructor; cbn in *; assumption. Qed.

Lemma dlens_rk1_sm : forall y k, dlens y -> dlens (set_matches (rk1_fields y) k).
Proof. intros y k H. destruct y. destruct H. constructor; cbn in *; assumption. Qed.

Lemma dlens_sm : forall x k, dlens x -> dlens (set_matches x k).
Proof. intros x k H. destruct x. destruct H. constructor; cbn in *; assumption. Qed.

Lemma dlens_LM_sm : forall x k, dlens x -> dlens (LM (set_matches x k)).
Proof.
  intros x k H. destruct x. destruct H.
  constructor; unfold LM, clear_hash; dsred; rewrite ?arr_len_fill, ?arr_len_set; cbn in *; assumption.
Qed.

(** The state's representation through the reset's last setters, with the memory and the state abstract: each field
    hypothesis at [y] gives the field at the updated state here, once, rather than by a conversion inside the walks
    below, where the same conversion (a field at [y] against a field at the updated state, over the walk's large
    memory term) costs the kernel minutes at Qed. *)
Lemma DST_rk1_sm : forall m L y k,
  dsA m L (set_matches (rk1_fields y) k) -> dsB m L y -> dsC m L y -> dsD m L (set_matches (rk1_fields y) k) ->
  dlt m L y -> ddt m L y -> dbt m L y -> dblc m L y -> dheap m L y -> ddep m L y ->
  dwin m L y -> dprev m L y -> dhead m L y -> dpend m L y -> dlens y -> dlay_ok L ->
  DST m L (set_matches (rk1_fields y) k).
Proof.
  intros m L y k A B C D lt dt bt blc heap dep win prev head pend LN LY.
  constructor; [exact A| exact B| exact C| exact D| exact lt| exact dt| exact bt| exact blc| exact heap| exact dep
               | exact win| exact prev| exact head| exact pend| exact (dlens_rk1_sm y k LN)| exact LY].
Qed.

Lemma DST_LM_sm : forall m L x k,
  dsA m L (LM (set_matches x k)) -> dsB m L x -> dsC m L x -> dsD m L (LM (set_matches x k)) ->
  dlt m L x -> ddt m L x -> dbt m L x -> dblc m L x -> dheap m L x -> ddep m L x ->
  dwin m L x -> dprev m L x -> dhead m L (LM (set_matches x k)) -> dpend m L x -> dlens x -> dlay_ok L ->
  DST m L (LM (set_matches x k)).
Proof.
  intros m L x k A B C D lt dt bt blc heap dep win prev head pend LN LY.
  constructor; [exact A| exact B| exact C| exact D| exact lt| exact dt| exact bt| exact blc| exact heap| exact dep
               | exact win| exact prev| exact head| exact pend| exact (dlens_LM_sm x k LN)| exact LY].
Qed.


Definition Z_DRESET_STACKU : Z := 192.

Section RESET.
  Hypothesis HTRI : tr_init_stmt.
  Hypothesis HCRC0 : crc32_null_stmtU.

  Definition dresetkeep_postU (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (L : dlay) (s : deflate_state) (ni ai no ao : Z) (p1 p2 : list byte) (opq : word) (p3 : list byte) (resv : word)
      (lo : Z) (m : mem) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom usegs)
      /\ munch [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968)] m m' /\ wmono usegs m m'
      /\ mem_inv usegs m'
      /\ stk usegs m' lo (bv_unsigned sp)
      /\ a0 = wz 0
      /\ rw_cells usegs m' (dl_S L) (zs_rawU (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) opq (wz 2) p3 (wz (rk_adler s)) resv)
      /\ exists k, DST m' L (set_matches (RK1 (rk_wrap s)) k).

  Lemma deflateResetKeep_anyU : forall (L : dlay) (s : deflate_state)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (msg opq dt : word) (p3 : list byte) (adl resv : word) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    DSTi m L s ->
    rw_cells usegs m (dl_S L) (zs_rawU (dl_As L) ni ai ti no ao to p1 p2 msg opq dt p3 adl resv) ->
    deflateStateCheck s = false -> - 2 <= ds_wrap s <= 2 ->
    ds_gzhead s = 0 ->
    stk usegs m lo (bv_unsigned sp) -> dlay_below L lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 160 ->
    mem_inv usegs m ->
    a0 = wz (dl_S L) ->
    evt usegs (dresetkeep_postU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L s ni ai no ao p1 p2 opq p3 resv
                 lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DRESETKEEPU) fc None m (seg_rom usegs)).
  Proof using HCRC0 HTRI.
    intros until m. intros ST ZS CHK WR HGZ STK BEL LOSP MI ->.
    open_DST ST. open_A GA. unfold zs_rawU, zs_pub in ZS. cbn [app] in ZS.
    pose proof LAY as LAY0. lay_open LAY. below_open BEL.
    pose proof (lo_S _ LAY0) as (_ & S8 & _). pose proof (lo_s _ LAY0) as BKs. unfold blk_ok in BKs.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia).
    assert (EUs : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
    pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968)] m) as MU.
    pose proof (wmono_refl usegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] m) as MUf.
    unfold Z_DRESETKEEPU.
    (* the frame (32 bytes), ra / s0 / s1 saved, a1 := -2 *)
    zstep. carve_frame 32%nat STK.
    zstep. zstep. zstep. zstep. zstep.
    (* deflateStateCheck: strm, zalloc, zfree, state non-NULL and 8-aligned, state->strm == strm *)
    zstep. if_false.
    ustep Z_DRK_TRAP. ustep Z_DRK_TRAP.
    ustep Z_DRK_TRAP. zstep. if_false.
    ustep Z_DRK_TRAP. zstep. if_false.
    ustep Z_DRK_TRAP. zstep. if_false.
    ustep Z_DRK_TRAP. ustep Z_DRK_TRAP.
    ustep Z_DRK_TRAP. zstep. if_false.
    (* the status test (0x1f52c): 57..113 by the bit mask at 0x10750, 42 and 666 by name; all reach 0x1f550 *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (evt_cut usegs (fun ms' => exists a3' a4' : word,
        ms' = MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz (dl_As L)) s1 (wz (dl_S L)) (wz (-2))
                      (sx32 (wz (ds_status s))) a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (wz (symaddr (Symbols.Ubsan.s_deflateResetKeep + 0x70)%Z)) fc None mm (seg_rom usegs))) end.
    { pose proof (state_check_cases s CHK) as CS. cbv zeta in CS.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        let bs := eval vm_compute in (option.default [] (image_bytes usegs (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x730)%Z) 8)) in
        assert (MASK : ro_cells usegs mm (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x730)%Z) [CB (length bs) bs])
          by (apply ro_cells_image; [assumption| vm_compute; reflexivity| lia| cbn; lia]) end.
      cbn [length] in MASK.
      destruct CS as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E in *.
      - zstep. zstep. zstep. zstep. if_true. zstep. zstep. if_false. zstep. zstep. if_true.
        apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. zstep. zstep. if_true. zstep. zstep. if_true. apply evt_done. do 2 eexists. reflexivity. }
    intros ms' (a3' & a4' & ->).
    (* the resets (0x1f550): a1 := 2, total_in / total_out / msg := 0, data_type := 2, pending_out := pending_buf,
       pending := 0 *)
    do 9 zs.
    (* the wrap test (0x1f574): a negative wrap is negated (UBSan's negation check at 0x1f580), then 2 or not *)
    destruct (Z.eq_dec (ds_wrap (rk_wrap s)) 2) as [W2|W2].
    - assert (EAD : rk_adler s = 0) by (unfold rk_adler; rewrite W2; reflexivity).
      zstep; if_cases K; zify_cond K; rewrite ?signed_wz in K by lia;
        try (change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia);
        [ assert (WP : 0 <= ds_wrap s) by (clear - K WR; Z.div_mod_to_equations; lia);
          assert (ERK : rk_wrap s = s)
            by (unfold rk_wrap; replace (ds_wrap s <? 0) with false by (symmetry; apply Z.ltb_ge; exact WP);
                reflexivity);
          rewrite ERK in W2
        | assert (WN : ds_wrap s < 0) by (clear - K WR; Z.div_mod_to_equations; lia);
          assert (ERK : rk_wrap s = set_wrap s (- ds_wrap s))
            by (unfold rk_wrap; replace (ds_wrap s <? 0) with true by (symmetry; apply Z.ltb_lt; exact WN);
                reflexivity);
          rewrite ERK in W2; dsred in W2;
          assert (EW : ds_wrap s = -2) by lia;
          (* neg; negw; bne a2,a3 to the trap (no overflow at -2); sw a3,48(s0); mv a2,a3 *)
          rewrite EW in *; zs; zs; ustep Z_DRK_TRAP; zs; zs ].
      (* 0x1f58c: sext.w; wrap = 2: GZIP_STATE (0x1f5b8), crc32(0, Z_NULL, 0) *)
      all: zs; zstep; if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia; [ | exfalso; lia].
      all: zs; zs; zs; zs.
      all: zstep; if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia; [exfalso; lia| ].
      all: clear K3; zs; zs; zs.
      all: assert (ESP32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
      all: lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
             eapply evt_cut; [eapply HCRC0; try eassumption; try (rewrite ESP32); try eassumption;
                              try (unfold CRCU_FRAME; lia); try lia | post_call segs mm] end.
      (* strm->adler := 0, last_flush := -2, _tr_init(s) *)
      all: zs; zs; zs; zs; zs; zs.
      all: tr_groups MUf WM; open_D GD.
      all: zstep; if_cases K4; [ zs | zs; zs; zs; zs ].
      all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (ST1 : DSTi mm L (RK0 (rk_wrap s))) by
             (rewrite ERK;
              constructor; [ | exact GB | exact GC | do 5 eexists; unfold dsD_cells, RK0; dsred; close_cells GD
                           | exact Glt | exact Gdt | exact Gbt | exact Gblc | exact Gheap
                           | exact Gdep | exact Gwin | exact Gprev | exact Ghead | exact Gpend
                           | close_lens LENS
                           | exact LAY ];
              do 5 eexists; unfold dsA_cells, RK0; dsred; rk_norm; rewrite ?HGZ; close_cells GA) end.
      all: clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend; try clear MUf.
      all: zstep; call (HTRI L (RK0 (rk_wrap s))); [exact ST1| eassumption| reflexivity| ].
      all: clear ST1; remember (tr_init (RK0 (rk_wrap s))) as Y eqn:EY.
      all: rename POST into STK; rename POST0 into POST.
      all: open_DST POST; open_A GA; open_D GD.
      all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
             pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] mm) as MUk;
             pose proof (wmono_refl usegs mm) as WMk end.
      all: do 18 zs.
      all: rewrite ESP32 in STK; release_frame FR STK (bv_unsigned sp).
      all: apply evt_done; unfold dresetkeep_postU; rewrite EAD; do 15 eexists; eexists.
      all: split; [reflexivity|]; split; [exact MU|]; split; [exact WM|];
           split; [lazymatch goal with H : mem_inv usegs ?mm |- mem_inv usegs ?mm => exact H end|];
           split; [exact STK|]; split; [reflexivity|]; split; [unfold zs_rawU, zs_pub; cbn [app]; exact ZS|].
      all: tr_groups MUk WMk.
      all: lazymatch type of GD with rw_cells _ _ _ (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: C4 ?w :: _) =>
             exists (bv_unsigned w) end.
      all: unfold RK1; rewrite <- EY.
      all: eapply DST_rk1_sm;
        [ abstract (do 5 eexists; unfold dsA_cells, rk1_fields; dsred; close_cells GA;
            unfold zx32; f_equal; rewrite unsigned_lit_wrap; apply Z.mod_mod_divide; exists 4294967296; reflexivity)
        | exact GB | exact GC
        | abstract (do 5 eexists; unfold dsD_cells, rk1_fields; dsred; close_cells GD;
            first [reflexivity | symmetry; apply Z_to_bv_lit_self | apply Z_to_bv_lit_self])
        | exact Glt | exact Gdt | exact Gbt | exact Gblc | exact Gheap | exact Gdep | exact Gwin | exact Gprev | exact Ghead
        | exact Gpend
        | lazymatch goal with |- dlens ?y => lazymatch goal with H : dlens y |- _ => exact H end end
        | exact LAY ].
    - (* wrap 0 or 1 after the reset (0x1f594): INIT_STATE, adler32(0, Z_NULL, 0) *)
      assert (EAD : rk_adler s = 1)
        by (unfold rk_adler; replace (ds_wrap (rk_wrap s) =? 2) with false by (symmetry; apply Z.eqb_neq; exact W2);
            reflexivity).
      zstep; if_cases K; zify_cond K; rewrite ?signed_wz in K by lia;
        try (change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia);
        [ assert (WP : 0 <= ds_wrap s) by (clear - K WR; Z.div_mod_to_equations; lia);
          assert (ERK : rk_wrap s = s)
            by (unfold rk_wrap; replace (ds_wrap s <? 0) with false by (symmetry; apply Z.ltb_ge; exact WP);
                reflexivity);
          rewrite ERK in W2
        | assert (WN : ds_wrap s < 0) by (clear - K WR; Z.div_mod_to_equations; lia);
          assert (ERK : rk_wrap s = set_wrap s (- ds_wrap s))
            by (unfold rk_wrap; replace (ds_wrap s <? 0) with true by (symmetry; apply Z.ltb_lt; exact WN);
                reflexivity);
          rewrite ERK in W2; dsred in W2;
          assert (EW : ds_wrap s = -1) by lia;
          rewrite EW in *; zs; zs; ustep Z_DRK_TRAP; zs; zs ].
      all: zs; zstep; if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia;
        [exfalso; first [lia | (revert K2; vm_compute; intros K2; discriminate K2)]| ].
      all: zs; zs; zs; zs.
      all: zstep; if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia; [exfalso; lia| ].
      all: clear K3; zs; zs; zs.
      all: assert (ESP32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
      all: lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
             eapply evt_cut; [eapply adler32_null_spec with (adler := 0) (len := 0); try eassumption;
                              try (rewrite ESP32); try eassumption; try (unfold ADLER32_FRAME; lia); try lia
                             | post_call segs mm] end.
      all: zs; zs; zs; zs; zs; zs; zs.
      all: tr_groups MUf WM; open_D GD.
      all: zstep; if_cases K4; [ zs | zs; zs; zs; zs ].
      all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (ST1 : DSTi mm L (RK0 (rk_wrap s))) by
             (rewrite ERK;
              constructor; [ | exact GB | exact GC | do 5 eexists; unfold dsD_cells, RK0; dsred; close_cells GD
                           | exact Glt | exact Gdt | exact Gbt | exact Gblc | exact Gheap
                           | exact Gdep | exact Gwin | exact Gprev | exact Ghead | exact Gpend
                           | close_lens LENS
                           | exact LAY ];
              do 5 eexists; unfold dsA_cells, RK0; dsred; rk_norm; rewrite ?HGZ; close_cells GA) end.
      all: clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend; try clear MUf.
      all: zstep; call (HTRI L (RK0 (rk_wrap s))); [exact ST1| eassumption| reflexivity| ].
      all: clear ST1; remember (tr_init (RK0 (rk_wrap s))) as Y eqn:EY.
      all: rename POST into STK; rename POST0 into POST.
      all: open_DST POST; open_A GA; open_D GD.
      all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
             pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] mm) as MUk;
             pose proof (wmono_refl usegs mm) as WMk end.
      all: do 18 zs.
      all: rewrite ESP32 in STK; release_frame FR STK (bv_unsigned sp).
      all: apply evt_done; unfold dresetkeep_postU; rewrite EAD; do 15 eexists; eexists.
      all: split; [reflexivity|]; split; [exact MU|]; split; [exact WM|];
           split; [lazymatch goal with H : mem_inv usegs ?mm |- mem_inv usegs ?mm => exact H end|];
           split; [exact STK|]; split; [reflexivity|]; split; [unfold zs_rawU, zs_pub; cbn [app]; exact ZS|].
      all: tr_groups MUk WMk.
      all: lazymatch type of GD with rw_cells _ _ _ (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: C4 ?w :: _) =>
             exists (bv_unsigned w) end.
      all: unfold RK1; rewrite <- EY.
      all: eapply DST_rk1_sm;
        [ abstract (do 5 eexists; unfold dsA_cells, rk1_fields; dsred; close_cells GA;
            unfold zx32; f_equal; rewrite unsigned_lit_wrap; apply Z.mod_mod_divide; exists 4294967296; reflexivity)
        | exact GB | exact GC
        | abstract (do 5 eexists; unfold dsD_cells, rk1_fields; dsred; close_cells GD;
            first [reflexivity | symmetry; apply Z_to_bv_lit_self | apply Z_to_bv_lit_self])
        | exact Glt | exact Gdt | exact Gbt | exact Gblc | exact Gheap | exact Gdep | exact Gwin | exact Gprev | exact Ghead
        | exact Gpend
        | lazymatch goal with |- dlens ?y => lazymatch goal with H : dlens y |- _ => exact H end end
        | exact LAY ].
  Qed.

  Definition dreset_postU (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (L : dlay) (s : deflate_state) (ni ai no ao : Z) (p1 p2 : list byte) (opq : word) (p3 : list byte) (resv : word)
      (lo : Z) (m : mem) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom usegs)
      /\ munch [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968); (dl_Ah L, dl_Ah L + 65536)] m m'
      /\ wmono usegs m m' /\ mem_inv usegs m'
      /\ stk usegs m' lo (bv_unsigned sp)
      /\ a0 = wz 0
      /\ rw_cells usegs m' (dl_S L) (zs_rawU (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) opq (wz 2) p3 (wz (rk_adler s)) resv)
      /\ DST m' L (LM (tr_init (RK0 (rk_wrap s)))).

  (** deflateReset (0x1ef6c) = deflateResetKeep + lm_init, at any wrap: U/Zg_dresetG's walk (UBSan's checks on strm,
      strm->state, CLEAR_HASH's last slot, the level and the table index) over [deflateResetKeep_anyU] *)
  Lemma deflateReset_anyU : forall (L : dlay) (s : deflate_state)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (msg opq dt : word) (p3 : list byte) (adl resv : word) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    DSTi m L s ->
    rw_cells usegs m (dl_S L) (zs_rawU (dl_As L) ni ai ti no ao to p1 p2 msg opq dt p3 adl resv) ->
    relro_clean m ->
    deflateStateCheck s = false -> - 2 <= ds_wrap s <= 2 ->
    0 <= ds_level s <= 9 -> ds_w_size s = 32768 -> ds_hash_size s = 32768 ->
    ds_gzhead s = 0 ->
    stk usegs m lo (bv_unsigned sp) -> dlay_below L lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_DRESET_STACKU ->
    mem_inv usegs m ->
    a0 = wz (dl_S L) ->
    evt usegs (dreset_postU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L s ni ai no ao p1 p2 opq p3 resv lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DRESETU) fc None m (seg_rom usegs)).
  Proof using HCRC0 HTRI.
    intros until m. intros ST ZS RC CHK WR HLV HW HH HGZ STK BEL LOSP MI ->.
    pose proof (st_lay _ _ _ _ ST) as LAY. lay_open LAY. pose proof BEL as BEL'. below_open BEL'.
    pose proof (lo_S _ LAY) as LS0. pose proof (lo_s _ LAY) as LSs0. pose proof (lo_h _ LAY) as LSh0.
    unfold blk_ok in LSs0, LSh0.
    unfold Z_DRESET_STACKU in LOSP. unfold zs_rawU, zs_pub in ZS. cbn [app] in ZS.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia).
    assert (EUs : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
    assert (EUh : bv_unsigned (wz (dl_Ah L)) = dl_Ah L) by (apply unsigned_lit; lia).
    assert (E32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968);
                            (dl_Ah L, dl_Ah L + 65536)] m) as MU.
    pose proof (wmono_refl usegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf.
    unfold Z_DRESETU.
    carve_frame 32%nat STK.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (ST0 : DSTi mm L s) end.
    { lazymatch goal with |- DSTi ?mm _ _ => apply (DSTi_agree m mm) end; [exact ST|]. eapply ag_blocks_munch; [exact LAY| exact MUf| exact WM| | | | |];
        cbn [disjoint_from]; slia. }
    clear MUf ST.
    call (deflateResetKeep_anyU L s ni ai ti no ao to p1 p2 msg opq dt p3 adl resv lo).
    1:{ exact ST0. } 1:{ unfold zs_rawU, zs_pub; cbn [app]; exact ZS. } 1:{ exact CHK. } 1:{ exact WR. } 1:{ exact HGZ. } 1:{ rewrite E32. exact STK. }
    1:{ rewrite E32. unfold dlay_below. repeat split; first [lia | assumption | (hnf; hnf in BS; lia) | (hnf; hnf in BNI; lia)]. } 1:{ rewrite E32. lia. } 1:{ exact MI. } 1:{ reflexivity. }
    subst x2. rewrite E32 in PC. rename PC into STK. rename PC1 into ZS. unfold zs_rawU, zs_pub in ZS. cbn [app] in ZS.
    clear ST0.
    destruct POST as [km POST].
    assert (EWX : ds_w_size (set_matches (RK1 (rk_wrap s)) km) = 32768)
      by (unfold rk_wrap; destruct (ds_wrap s <? 0); exact HW).
    assert (EHX : ds_hash_size (set_matches (RK1 (rk_wrap s)) km) = 32768)
      by (unfold rk_wrap; destruct (ds_wrap s <? 0); exact HH).
    assert (RLX : 0 <= ds_level (set_matches (RK1 (rk_wrap s)) km) <= 9)
      by (unfold rk_wrap; destruct (ds_wrap s <? 0); exact HLV).
    pose proof (LM_RK1m (rk_wrap s) km) as ELM.
    revert POST EWX EHX RLX ELM.
    generalize (set_matches (RK1 (rk_wrap s)) km) as X.
    intros X POST EWX EHX RLX ELM.
    assert (RLX' : - 2^31 <= ds_level X < 2^31) by lia.
    pose proof (cfg_ranges (ds_level X)) as (Rg & Rl & Rn & Rc).
    open_DST POST. open_A GA. open_D GD. rewrite EWX, EHX in GA.

    unfold dhead, u16arr in Ghead.
    pose proof (av16_zlength (ds_head X) 32768 ltac:(lia)) as LH.
    destruct (u8arr_split3 _ (dl_Ah L) _ (Z.to_nat 65534) 2 Ghead ltac:(lia)) as (H1 & H2 & _). clear Ghead.
    replace (dl_Ah L + Z.of_nat (Z.to_nat 65534)) with (dl_Ah L + 65534) in H2 by lia.
    apply rw_cells_of_u8arr in H1. rewrite length_firstn, Nat.min_l in H1 by lia.
    pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212);
                            (dl_As L + 5881, dl_As L + 5968); (dl_Ah L, dl_Ah L + 65536)] x14) as MUf.
    pose proof (wmono_refl usegs x14) as WMf.
    zstep. if_true.
    (* the UBSan checks on strm, strm->state and CLEAR_HASH's head + (hash_size - 1) * 2, then the store of
       head[hash_size - 1] and memset's arguments *)
    uwalk (symaddr (Symbols.Ubsan.s_deflateReset + 0x74)%Z) (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z).
    zs.
    uwalk (symaddr (Symbols.Ubsan.s_deflateReset + 0xa8)%Z) (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z).
    zs. zs. zs. zs.
    lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
      eapply evt_cut; [eapply memset_callZ with (D := dl_Ah L) (C := 0) (N := 65534);
                       [exact H1| eassumption| lia| lia| lia| lia] | post_call segs mm] end.
    lazymatch type of POST with rw_cells _ ?mm _ _ => rename mm into mhd end.
    pose proof (dlens_sm X 0 LENS) as LENSz.
    pose proof (dhead_LM_cleared mhd L (set_matches X 0) EHX LENSz POST H2) as Ghead. clear LENSz.
    clear POST H2.
    pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212);
                            (dl_As L + 5881, dl_As L + 5968)] mhd) as MUg.
    pose proof (wmono_refl usegs mhd) as WMg.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (RC' : relro_clean mm) end.
    { eapply relro_clean_munch; [exact RC| exact MU|]. unfold RELRO_LO, RELRO_HI. cbn [disjoint_from].
      destruct (lo_s L LAY) as (_ & _ & _ & Ds). destruct (lo_h L LAY) as (_ & _ & _ & Dh). first [lia | (hnf in BSimg; lia)]. }

    pose proof (configG_relro _ (ds_level X) RC' RLX) as CFG.

    replace (Z_CFG_TABLEG + 16 * ds_level X) with (ds_level X * 16 + Z_CFG_TABLEG) in CFG by lia.
    unfold Z_CFG_TABLEG in CFG.
    (* the level, its bound check; the table's index and its wrap check *)
    (* 1.4 lm_init: sw zero,0(s1) matches; sw zero,32(s1) (5960, a junk cell) *)
    zs. zs. zs. zs. ustep (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z).
    zs.
    rewrite (Z.shiftl_mul_pow2 (ds_level X) 4) by lia. change (2^4) with 16.
    zs. zs. zs. ustep (symaddr (Symbols.Ubsan.s_deflateReset + 0x140)%Z).
    zs. zs.
    let b := eval cbv in Z_CFG_TABLEG in replace (wz (b + ds_level X * 16)) with (wz (ds_level X * 16 + b)) by (f_equal; lia).
    zs. (* sw zero,4(s1): insert *)
    zs. zs. zs. zs.
    rewrite !zx16_small by lia.
    zs. zs. zs. zs. zs. zs. zs.
    zs. zs. zs.
    merge44 GA 31%nat.
    zs.
    split8 GA 31%nat.
    zs. zs. zs. zs. zs. zs.
    release_frame FR STK (bv_unsigned sp).
    apply evt_done. unfold dreset_postU. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|].
    split; [lazymatch goal with H : mem_inv usegs ?mm |- mem_inv usegs ?mm => exact H end|].
    split; [exact STK|]. split; [reflexivity|].
    split; [unfold zs_rawU, zs_pub; cbn [app]; exact ZS|].
    rewrite ELM. tr_groups MUf WMf. tr_groups MUg WMg.

    eapply DST_LM_sm.
    - abstract (do 5 eexists; unfold dsA_cells, LM, clear_hash; dsred; rewrite EWX, EHX; unfold MIN_MATCH;
      change (3 - 1) with 2; change (2 * 32768) with 65536; close_cells GA).
    - exact GB.
    - exact GC.
    - abstract (do 5 eexists; unfold dsD_cells, LM, clear_hash; dsred; close_cells GD).
    - exact Glt.
    - exact Gdt.
    - exact Gbt.
    - exact Gblc.
    - exact Gheap.
    - exact Gdep.
    - exact Gwin.
    - exact Gprev.
    - exact Ghead.
    - exact Gpend.
    - exact LENS.
    - exact LAY.
  Qed.
End RESET.
