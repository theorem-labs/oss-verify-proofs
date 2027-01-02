(** * GzDP.DP_Bridge: deflateParams' call contract ([Gz.GzDeflCalls.dparams_spec]'s body) from the machine proof
(* reloc_lits: moved to the unpatched link (             ) *)

    In the shape of t1-uncompress's [GzW.DBridge.dreset_call], over the instance [GzW.DInstance]:
    - [gd_params_of]: the model's deflateParams on the call's stream with no input ([DInstance.call_strm] with
      [inb = []]), the result's output, and the return code.
    - [dparams_call]: from [DP_Stmt.deflateParams_in_stmtg4] (a section hypothesis; [DP_Closed.deflateParams_g4_r]
      gives it from deflate_rle) at the layout [dlay_of S NI no d], where [NI] is next_in's representative above
      every block and the stack ([ni mod 2^64 + 2^64], as the kit's empty-input case allows).
    The state invariant's facts at deflateParams are section hypotheses in the form of gz-deflate-arms'
    [GzDA.DA_PathBr] ([DP_PATH], [DP_DINV], [DP_STRM]); the env laws are DBridge's, its PROPOSED ones included. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image Cells Step Arr Frame ZBridge.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_defl_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInitKit DInstance DBridge.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDP Require Import DP_Model DP_Stmt.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** deflateParams(strm, level, strategy) with [ao] bytes of room and no input: the new state, the bytes written
    at next_out, the return code. *)
Definition gd_params_of {ptr} (d : dstate ptr) (ao level strategy : Z) : dstate ptr * list Z * Z :=
  let x0 := DeflateState.set_strm (dd_x d) (call_strm (ds_strm (dd_x d)) [] ao) in
  let '(x1, rc) := deflateParams_core x0 level strategy in
  (set_dx d x1, rev (cs_out_rev (ds_strm x1)), rc).

(** [DST] reads only the five blocks' addresses and the stream's (not next_in / next_out), and not the stream
    fields of the state. *)
Lemma DST_relay : forall m L L' x x',
  DST m L x -> dl_S L' = dl_S L -> dl_As L' = dl_As L -> dl_Aw L' = dl_Aw L -> dl_Ap L' = dl_Ap L ->
  dl_Ah L' = dl_Ah L -> dl_Ab L' = dl_Ab L -> x' = DeflateState.set_strm x (ds_strm x') ->
  DST m L' x'.
Proof.
  intros m [S As Aw Ap Ah Ab NI NO] [S' As' Aw' Ap' Ah' Ab' NI' NO'] x x' D E1 E2 E3 E4 E5 E6 EX.
  cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab] in *. subst S' As' Aw' Ap' Ah' Ab'. rewrite EX.
  destruct x. destruct D as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY].
  destruct LAY. constructor; [exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc
    | exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| destruct LENS; constructor; assumption
    | constructor; assumption].
Qed.

Lemma skipn_map_b8 : forall (k : nat) (l : list Z), skipn k (map (Z_to_bv 8) l) = map (Z_to_bv 8) (skipn k l).
Proof.
  intros k. induction k as [|k IH]; intros l; [reflexivity|].
  destruct l as [|a l]; [reflexivity|]. cbn [map skipn]. apply IH.
Qed.

(** The window after the call: the output at its front, the rest as it was. *)
Lemma outv_lput : forall (w : list Z) (c : cstrm), (length (cs_out_rev c) <= length w)%nat ->
  outv (gz_bytes w) c = gz_bytes (lput w 0 (rev (cs_out_rev c))).
Proof.
  intros w c _. unfold outv, lput, gz_bytes, zb8. change (Z.to_nat 0) with 0%nat.
  rewrite firstn_O, app_nil_l, Nat.add_0_l, map_app, length_rev. f_equal. apply skipn_map_b8.
Qed.

Lemma wz_ni_rep : forall ni, wz (ni mod 2 ^ 64 + 2 ^ 64 + 0) = wz ni.
Proof.
  intros ni. rewrite <- (Z_to_bv_mod64 (ni mod 2 ^ 64 + 2 ^ 64 + 0)).
  replace (ni mod 2 ^ 64 + 2 ^ 64 + 0) with (ni mod 2 ^ 64 + 1 * 2 ^ 64) by lia.
  rewrite Z.mod_add by lia. rewrite Z.mod_mod by lia. apply Z_to_bv_mod64.
Qed.

Section Bridge.
Context {St ptr IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr (dstate ptr) IS.
Variable addr : ptr -> Z.
Variable dinv : deflate_state -> Prop.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.

Hypothesis L_mi : law_mem_inv psegs env.
Hypothesis L_stk : law_stk psegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_own : law_own_write psegs addr env frame.
Hypothesis L_heap : law_heap_below addr env.
(** the kit's env laws (GzEnvLaws, batch C): relro untouched, owned blocks outside the image (C10) and off
    address 0, the free stack above the image (C13), sp below 2^62 *)
Hypothesis L_relro : law_relro env RELRO_LO RELRO_HI.
Hypothesis L_img : law_heap_img addr env 0x10000 0x5f000.
Hypothesis L_loimg : law_lo_img env 0x5f000.
Hypothesis L_pos : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => 0 < fst iv) (fp_of addr O).
Hypothesis L_sp : law_sp_bound env.

(** the machine proof ([DP_Closed.deflateParams_g4_r]) *)
Hypothesis HDP : deflateParams_in_stmtg4.

(** the state invariant at deflateParams (gz-deflate-arms' [DA_PathBr], to be stated there) *)
Hypothesis DP_PATH : forall x level strategy ao, dinv x -> - 2 ^ 31 <= level < 2 ^ 31 -> - 2 ^ 31 <= strategy < 2 ^ 31 ->
  0 <= ao < 2 ^ 31 ->
  let x0 := DeflateState.set_strm x (call_strm (ds_strm x) [] ao) in
  dparams_path4 [] level strategy (deflateParams_core x0 level strategy) x0.
Hypothesis DP_DINV : forall x level strategy ao, dinv x -> - 2 ^ 31 <= level < 2 ^ 31 -> - 2 ^ 31 <= strategy < 2 ^ 31 ->
  0 <= ao < 2 ^ 31 ->
  dinv (fst (deflateParams_core (DeflateState.set_strm x (call_strm (ds_strm x) [] ao)) level strategy)).
Hypothesis DP_STRM : forall x level strategy ao, dinv x -> - 2 ^ 31 <= level < 2 ^ 31 -> - 2 ^ 31 <= strategy < 2 ^ 31 ->
  0 <= ao < 2 ^ 31 ->
  let r := deflateParams_core (DeflateState.set_strm x (call_strm (ds_strm x) [] ao)) level strategy in
  let c1 := ds_strm (fst r) in
  cs_next_in c1 = 0 /\ cs_avail_in c1 = 0 /\ (length (cs_out_rev c1) <= Z.to_nat ao)%nat
  /\ cs_avail_out c1 = ao - Z.of_nat (length (cs_out_rev c1)) /\ - 2 ^ 31 <= snd r < 2 ^ 31.
(** zrd's "not finished" flag (pc-deflate's commit B): deflateParams keeps an unfinished stream unfinished
    (gz-deflate-arms' [GzDA.DA_ParamsBr.dparams_live], (v)) *)
Hypothesis DP_LIVE : forall x level strategy ao, dinv x -> - 2 ^ 31 <= level < 2 ^ 31 -> - 2 ^ 31 <= strategy < 2 ^ 31 ->
  0 <= ao < 2 ^ 31 -> ds_status x <> FINISH_STATE ->
  ds_status (fst (deflateParams_core (DeflateState.set_strm x (call_strm (ds_strm x) [] ao)) level strategy))
  <> FINISH_STATE.

Lemma dparams_call : forall (O : list (ptr * Z)) (S ni no level strategy : Z) (d : dstate ptr) (b : bool) (w : list Z)
    (p1 p2 : list byte) (Kx : list (Z * Z))
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z),
  in_int level -> in_int strategy -> 0 <= zlen w < 2 ^ 31 ->
  disj_all ((S, S + ZSTREAM_PUB) :: (no, no + zlen w) :: (S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) Kx ->
  owned_in addr O ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of addr (dblocks d)) ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) no (zlen w) ->
  Forall (fun iv => owned_in addr O [iv] \/ bv_unsigned sp <= fst iv) Kx ->
  env c s m O sp tp lo ->
  rw_cells psegs m S (zs_head ni 0 (d_tin d) no (zlen w) (d_tout d) p1 p2) -> zrdf addr dinv b m S d ->
  u8arr psegs m no (gz_bytes w) ->
  lo <= bv_unsigned sp - Z_DPARAMS_STACK -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  implM psegs (mret (gd_params_of d (zlen w) level strategy)) s
    (gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] Kx (fun _ => O)
       (fun r _ m' a0' => let '(d', outb, rc) := r in
          a0' = gzw rc /\ in_int rc /\ zlen outb <= zlen w /\ dblocks d' = dblocks d
          /\ (exists p1' p2', rw_cells psegs m' S (zs_head ni 0 (d_tin d') (no + zlen outb) (zlen w - zlen outb) (d_tout d') p1' p2'))
          /\ u8arr psegs m' no (gz_bytes (lput w 0 outb)) /\ exists b', zrdf addr dinv b' m' S d' /\ (b = true -> b' = true)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (gzw level) (gzw strategy) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZL_DEFLATEPARAMS) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros HLV HSG HW DJ OW WAP KO ENV ZH [ZRD LIVE] U LOSP SP16 FRM.
  unfold in_int in HLV, HSG.
  destruct ZRD as ((p3 & resv & PR) & DS & INV).
  pose proof (DP_PATH (dd_x d) level strategy (zlen w) INV HLV HSG HW) as PATH. cbv zeta in PATH.
  pose proof (DP_DINV (dd_x d) level strategy (zlen w) INV HLV HSG HW) as INV1.
  pose proof (DP_LIVE (dd_x d) level strategy (zlen w) INV HLV HSG HW) as LIVE1.
  pose proof (DP_STRM (dd_x d) level strategy (zlen w) INV HLV HSG HW) as FACTS. cbv zeta in FACTS.
  unfold gd_params_of. cbv zeta.
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI. pose proof (L_stk _ _ _ _ _ _ _ ENV) as STK.
  pose proof (L_relro _ _ _ _ _ _ _ ENV) as RC. pose proof (L_sp _ _ _ _ _ _ _ ENV) as SPB.
  pose proof (owned_in_bounds addr env L_heap L_pos _ _ _ _ _ _ _ _ ENV OW) as BND.
  unfold dblocks, fp_of in BND, WAP. cbn [map fst snd] in BND, WAP.
  apply Forall_cons_iff in BND. destruct BND as [(BS1 & BS2) BND]. cbn [fst snd] in BS1, BS2.
  apply Forall_cons_iff in BND. destruct BND as [(BO1 & BO2) BND]. cbn [fst snd] in BO1, BO2.
  apply Forall_cons_iff in BND. destruct BND as [(Bs1 & Bs2) BND]. cbn [fst snd] in Bs1, Bs2.
  apply Forall_cons_iff in BND. destruct BND as [(Bw1 & Bw2) BND]. cbn [fst snd] in Bw1, Bw2.
  apply Forall_cons_iff in BND. destruct BND as [(Bp1 & Bp2) BND]. cbn [fst snd] in Bp1, Bp2.
  apply Forall_cons_iff in BND. destruct BND as [(Bh1 & Bh2) BND]. cbn [fst snd] in Bh1, Bh2.
  apply Forall_cons_iff in BND. destruct BND as [(Bb1 & Bb2) _]. cbn [fst snd] in Bb1, Bb2.
  cbn [disjoint_from] in WAP. unfold ZSTREAM_SIZE, ZSTREAM_PUB in *.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (Z.mod_pos_bound ni (2 ^ 64) ltac:(lia)) as NIB.
  assert (LOHI : lo < 2 ^ 62) by (unfold Z_DPARAMS_STACK, Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOSP; lia).
  assert (LWZ : Z.of_nat (length (gz_bytes w)) = zlen w) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  assert (LW : length (gz_bytes w) = Z.to_nat (zlen w)) by (unfold gz_bytes, zlen; rewrite length_map; lia).
  set (x := dd_x d) in *. set (c0 := ds_strm x) in *.
  set (x0 := DeflateState.set_strm x (call_strm c0 [] (zlen w))) in *.
  set (NI := ni mod 2 ^ 64 + 2 ^ 64).
  set (L := dlay_of addr S NI no d).
  (* the kit's premises at L *)
  assert (DR : DREP m L x0).
  { split.
    - exists p1, p2, p3, resv. unfold zs_call_cells. apply (proj2 (rw_cells_app psegs m S _ _)). split.
      + subst x0 L NI. cbn [DeflateState.set_strm ds_strm call_strm cstrm_of_call dcall zc_input zc_avail_out zc_strm
                         cs_next_in cs_avail_in cs_total_in cs_total_out cs_out_rev cs_avail_out map zlength
                         zstrm_of_cs zs_total_in zs_total_out dlay_of dl_NI dl_NO length Z.of_nat].
        rewrite wz_ni_rep, Z.add_0_r. exact ZH.
      + cbn [cells_size csize Nat.add]. change (Z.of_nat 48) with 48.
        subst x0 L. cbn [DeflateState.set_strm ds_strm call_strm cstrm_of_call dcall zc_strm zstrm_of_cs
                         cs_msg cs_data_type cs_adler zs_msg zs_data_type zs_adler].
        unfold zs_priv_cells, dlay_of in PR |- *. cbn [dl_As] in PR |- *. exact PR.
    - eapply DST_relay; [exact DS| reflexivity..| subst x0; reflexivity]. }
  assert (BEL : dlay_below L lo (bv_unsigned sp)).
  { pose proof (L_loimg _ _ _ _ _ _ _ ENV) as LOI.
    pose proof (owned_in_img addr env L_img _ _ _ _ _ _ _ _ _ _ ENV OW) as SIMG.
    subst L NI. unfold dlay_below, dbel_S, dbel_NI. repeat split; try exact SIMG;
    unfold dlay_of; cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NI];
    clear - BS1 BS2 Bs2 Bw2 Bp2 Bh2 Bb2 SPB NIB RSP LOI; lia. }
  assert (IO : dio_sep L (zlength (@nil Z)) (Z.of_nat (length (gz_bytes w))) lo).
  { pose proof (owned_in_img addr env L_img _ _ _ _ _ _ _ _ _ _ ENV (Forall_inv_tail OW)) as NOIMG.
    rewrite LWZ. subst L NI. unfold dlay_of, zlength.
    constructor; unfold dsep_NI, apart;
      cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NI dl_NO length Z.of_nat];
      clear - BS1 BS2 BO1 BO2 Bs1 Bs2 Bw1 Bw2 Bp1 Bp2 Bh1 Bh2 Bb1 Bb2 WAP HW NIB SPB RSP LOHI NOIMG; lia. }
  assert (DOUT : dout m L (gz_bytes w) (ds_strm x0)).
  { unfold dout, outv. subst x0 L. cbn [DeflateState.set_strm ds_strm call_strm cstrm_of_call cs_out_rev rev zb8 map app
                                       length skipn dlay_of dl_NO]. exact U. }
  assert (DIN : din m L []) by (left; reflexivity).
  change (DeflateState.set_strm (dd_x d) (call_strm (ds_strm (dd_x d)) [] (zlen w))) with x0 in INV1, FACTS, LIVE1.
  destruct (deflateParams_core x0 level strategy) as [x1 rc] eqn:ER.
  rewrite ?ER in INV1, FACTS, LIVE1. cbn [fst snd] in INV1, FACTS, LIVE1.
  destruct FACTS as (NI1 & AI1 & OL1 & AO1 & RC1).
  apply implM_ret.
  eapply evt_mono.
  { eapply (HDP L x0 level strategy [] (gz_bytes w) lo); [exact DR| exact DIN| exact DOUT| exact MI| exact RC| exact STK
      | exact LOSP| exact SP16| exact BEL| exact IO| rewrite ER; exact PATH| | reflexivity| apply Z_to_bv_mod64| apply Z_to_bv_mod64].
    rewrite ER. cbn [fst]. rewrite LW. clear - OL1. lia. }
  intros ms' POST. rewrite ER in POST. cbn [fst snd] in POST.
  destruct POST as (u0 & u1 & u2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & STK' & DR' & DIN' & DOUT').
  clear PATH DR DOUT IO BEL DIN PR ZH U DS.
  unfold gz_post. do 15 eexists. exists F, fc, m'.
  split; [reflexivity|]. split; [exact FRM|].
  (* the callee's writes, the stream's 112 bytes split as disj_all lists them *)
  assert (MUs : munch [(lo, bv_unsigned sp); (S, S + 48); (S + 48, S + 112); (addr (dd_s d), addr (dd_s d) + 5968);
                       (addr (dd_w d), addr (dd_w d) + 65536); (addr (dd_p d), addr (dd_p d) + 65536);
                       (addr (dd_h d), addr (dd_h d) + 65536); (addr (dd_b d), addr (dd_b d) + 65536);
                       (no, no + zlen w)] m m').
  { eapply munch_weaken; [| exact MU']. intros y Hy. subst L. unfold dlay_of.
    cbn [outside dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NO] in Hy |- *. rewrite LWZ.
    clear - Hy. lia. }
  assert (MUO : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m').
  { eapply munch_weaken; [| exact MUs]. intros y Hy.
    apply (sub_fp_of_in _ ((lo, bv_unsigned sp) :: (S, S + 112) :: (no, no + zlen w) :: fp_of addr (dblocks d))).
    - unfold dblocks, fp_of. cbn [map fst snd].
      constructor; [exists (lo, bv_unsigned sp); split; [left; reflexivity| cbn; clear; lia]|].
      constructor; [exists (S, S + 112); split; [right; left; reflexivity| cbn; clear; lia]|].
      constructor; [exists (S, S + 112); split; [right; left; reflexivity| cbn; clear; lia]|].
      constructor; [exists (addr (dd_s d), addr (dd_s d) + 5968); split; [do 3 right; left; reflexivity| cbn; clear; lia]|].
      constructor; [exists (addr (dd_w d), addr (dd_w d) + 65536); split; [do 4 right; left; reflexivity| cbn; clear; lia]|].
      constructor; [exists (addr (dd_p d), addr (dd_p d) + 65536); split; [do 5 right; left; reflexivity| cbn; clear; lia]|].
      constructor; [exists (addr (dd_h d), addr (dd_h d) + 65536); split; [do 6 right; left; reflexivity| cbn; clear; lia]|].
      constructor; [exists (addr (dd_b d), addr (dd_b d) + 65536); split; [do 7 right; left; reflexivity| cbn; clear; lia]|].
      constructor; [exists (no, no + zlen w); split; [do 2 right; left; reflexivity| cbn; clear; lia]|].
      constructor.
    - apply (owned_sub_fp addr O lo (bv_unsigned sp) _ OW). exact Hy. }
  destruct (L_own _ _ _ _ _ _ _ _ ENV MUO WM' MI') as [ENV' FR'].
  split; [exact ENV'|]. split; [exact FR'|].
  split.
  { apply (GzCall.disj_all_keeps psegs _ Kx m m' MUs WM').
    pose proof (kept_off_stack addr env L_sep _ _ _ _ _ _ _ Kx ENV KO) as KS.
    unfold disj_all in DJ |- *. rewrite Forall_forall in DJ, KS |- *. intros [a e] Hin.
    specialize (DJ _ Hin). specialize (KS _ Hin). unfold dblocks, fp_of in DJ.
    cbn [map fst snd disjoint_from] in DJ, KS |- *.
    clear - DJ KS. lia. }
  destruct DR' as [(p1' & p2' & p3' & resv' & ZC') DS'].
  unfold zs_call_cells in ZC'. apply (proj1 (rw_cells_app psegs m' S _ _)) in ZC'. destruct ZC' as [ZP' ZQ'].
  cbn [cells_size csize Nat.add] in ZQ'. change (Z.of_nat 48) with 48 in ZQ'.
  set (c1 := ds_strm x1) in *.
  assert (ZO : zlen (rev (cs_out_rev c1)) = Z.of_nat (length (cs_out_rev c1))) by (unfold zlen; rewrite length_rev; reflexivity).
  cbv beta iota.
  split; [unfold gzw; reflexivity|].
  split; [exact RC1|].
  split; [rewrite ZO; clear - OL1 HW; unfold zlen in *; lia|].
  split; [reflexivity|].
  split.
  { exists p1', p2'. subst L NI. unfold dlay_of in ZP'. cbn [dl_NI dl_NO] in ZP'.
    rewrite NI1, AI1, AO1 in ZP'. rewrite wz_ni_rep in ZP'. rewrite ZO.
    unfold d_tin, d_tout, set_dx. cbn [dd_x]. fold c1. exact ZP'. }
  split.
  { unfold dout in DOUT'. subst L. unfold dlay_of in DOUT'. cbn [dl_NO] in DOUT'.
    rewrite outv_lput in DOUT' by (clear - OL1 HW; unfold zlen in *; lia). exact DOUT'. }
  (* the flag: the same b, deflateParams keeps the stream unfinished *)
  exists b. split; [split|].
  - unfold zrd, set_dx. cbn [dd_x dd_s dd_w dd_p dd_h dd_b].
    split; [| split; [| exact INV1]].
    + exists p3', resv'. fold c1. unfold zs_priv_cells, dlay_of in ZQ' |- *. subst L. cbn [dl_As] in ZQ' |- *. exact ZQ'.
    + eapply DST_relay; [exact DS'| reflexivity..| destruct x1; reflexivity].
  - intros Hb. unfold set_dx. cbn [dd_x]. exact (LIVE1 (LIVE Hb)).
  - intros Hb. exact Hb.
Qed.

(** pc-deflate's [GzDeflCalls.dparams_spec] for the instance: the record's return is [mret], its deflateParams
    [gd_params_of], deflateParams at 0x19098 with at least [Z_DPARAMS_STACK] of stack. *)
Hypothesis GRET : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis GDP : forall d ao level strategy, gd_params gops d ao level strategy = gd_params_of d ao level strategy.
Variables (cpc_of cstack_of : gz_callee -> Z).
Hypothesis CPC : cpc_of CDeflateParams = ZL_DEFLATEPARAMS.
Hypothesis CSTK : Z_DPARAMS_STACK <= cstack_of CDeflateParams.

Theorem dparams_spec_inst :
  dparams_spec psegs gops cpc_of cstack_of addr (zrdf addr dinv) d_tin d_tout dblocks env frame.
Proof.
  unfold dparams_spec, call_contract. intros O S ni no level strategy d b w p1 p2 Kx HLV HSG HW DJ OW WAP.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
         ENV PRE LO SP16 FRM.
  destruct PRE as (ZH & ZRD & U & -> & -> & -> & KO).
  rewrite GRET, GDP, CPC.
  apply (dparams_call O S ni no level strategy d b w p1 p2 Kx ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
           s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo HLV HSG HW DJ OW WAP KO ENV ZH ZRD U); [lia| exact SP16| exact FRM].
Qed.

End Bridge.
