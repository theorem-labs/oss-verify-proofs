(** * GzUW.UW_DBridgeD — deflate()'s call contract from the U machine theorem (U-B2 row 16, learnings-courier,
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
    2026-10-22)

    The U twin of GzW.DBridgeD.  [deflate_call]: from the call's env, the stream's zs_head / zrd, the input bytes and
    the output window, deflate (0x1f880, [GzUW.UW_DA_Path4.deflate_in_stmtg4]) returns in gz_post with gz_deflate's
    result: the bytes used and written, the stream's new public cells, zrd of the new state, and the window with the
    output at its front.  The kit's layout is [UW_DInstance.dlay_of] at the call's next_in / next_out; with no input
    next_in is represented by ni + 2^64 (the kit ref's [din]).  Section hypotheses: [GzUW.UW_DBridge]'s, the deflate
    theorem, and gz-deflate-arms' two call lemmas in the plain file's shape.  The proof is the plain one at [usegs],
    with the U image's top 0x43000. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image Cells Step Arr Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zlib_iface Z_dview Z_drep Z_dkit Z_defl_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_DInit2c UW_DInstance UW_DBridge UW_DA_Path4.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** The kit's state relation does not read next_in / next_out. *)
Lemma DST_io : forall m S As Aw Ap Ah Ab NI NO NI' NO' x,
  DST m (mkDL S As Aw Ap Ah Ab NI NO) x -> DST m (mkDL S As Aw Ap Ah Ab NI' NO') x.
Proof.
  intros until x. intros [HA HB HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay].
  constructor; [exact HA| exact HB| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap| exact Hdep
               | exact Hwin| exact Hprev| exact Hhead| exact Hpend| exact Hlens|].
  destruct Hlay; constructor; assumption.
Qed.

Lemma zb8_mod256 : forall l, zb8 (map (fun v => v mod 256) l) = gz_bytes l.
Proof.
  intros l. unfold zb8, gz_bytes. rewrite map_map. apply map_ext. intros v.
  apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  rewrite Zmod_mod. reflexivity.
Qed.

Lemma bytes_ok_mod256 : forall l, bytes_okP (map (fun v => v mod 256) l).
Proof. intros l. unfold bytes_okP. apply Forall_map. apply Forall_forall. intros v _. apply Z.mod_pos_bound. lia. Qed.

Lemma gz_bytes_lput0 : forall w outb, (length outb <= length w)%nat ->
  gz_bytes (lput w 0 outb) = gz_bytes outb ++ skipn (length outb) (gz_bytes w).
Proof.
  intros w outb H. unfold lput, gz_bytes. change (Z.to_nat 0) with 0%nat. rewrite firstn_O. cbn [app Nat.add]. rewrite map_app, skipn_map. reflexivity.
Qed.

Lemma wz_mod : forall v, wz (v mod 2 ^ 64) = wz v.
Proof.
  intros v. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N]. rewrite Zmod_mod. reflexivity.
Qed.

Section BridgeD.
Context {St ptr IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr (dstate ptr) IS.
Variable addr : ptr -> Z.
Variable dinv : deflate_state -> Prop.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.

Hypothesis L_mi : law_mem_inv usegs env.
Hypothesis L_stk : law_stk usegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_own : law_own_write usegs addr env frame.
Hypothesis L_heap : law_heap_below addr env.
(** env laws (as in [GzUW.UW_DBridge]) *)
Hypothesis L_relro : forall c s m O sp tp lo, env c s m O sp tp lo -> relro_clean m.
Hypothesis L_img : forall c s m O sp tp lo, env c s m O sp tp lo ->
  Forall (fun iv => snd iv <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= fst iv) (fp_of addr O).
Hypothesis L_loimg : forall c s m O sp tp lo, env c s m O sp tp lo -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
Hypothesis L_pos : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => 0 < fst iv) (fp_of addr O).
Hypothesis L_sp : forall c s m O sp tp lo, env c s m O sp tp lo -> bv_unsigned sp < 2 ^ 62.

(** deflate() on the patched UBSan link ([GzUW.UW_DA_Top4]) *)
Hypothesis HDEFL : deflate_in_stmtg4.
(** gz-deflate-arms' call lemmas (DA_PathBr), in the shape asked of it *)
Hypothesis PATH : forall ds zc flush, dinv ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  defl_pathg4 (zc_input zc) flush (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush)
              (DeflateState.set_strm ds (cstrm_of_call zc)).
Hypothesis CORE : forall ds zc flush, dinv ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  let x1 := fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  let rc := snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  dinv x1 /\ 0 <= cs_next_in (ds_strm x1) <= zlength (zc_input zc)
  /\ cs_next_in (ds_strm x1) + cs_avail_in (ds_strm x1) = zlength (zc_input zc)
  /\ Z.of_nat (length (cs_out_rev (ds_strm x1))) + cs_avail_out (ds_strm x1) = zc_avail_out zc
  /\ 0 <= cs_avail_out (ds_strm x1) /\ - 2 ^ 31 <= rc < 2 ^ 31.
Hypothesis DINV_ZOK : forall x, dinv x -> zstrm_okP (zstrm_of_cs (ds_strm x)).
(** the facts zrd's "not finished" flag needs (pc-deflate's commit B; GzDA.DA_PathBr's deflate_core_live,
    deflate_core_fin_all_in, deflate_core_no_stream_error, deflate_core_all_in, deflate_core_buf_error, and
                  's four return codes), each at a call as PATH / CORE are *)
Hypothesis LIVE : forall ds zc flush, dinv ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 -> ds_status ds <> FINISH_STATE -> flush <> Z_FINISH ->
  ds_status (fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush)) <> FINISH_STATE.
Hypothesis FIN_ALL_IN : forall ds zc flush, dinv ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK ->
  zlength (zc_input zc) < 2 ^ 31 -> zc_avail_out zc < 2 ^ 31 ->
  ds_status (fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush)) = FINISH_STATE ->
  (ds_status ds <> FINISH_STATE \/ zc_input zc = []) ->
  cs_next_in (ds_strm (fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush))) = zlength (zc_input zc).
Hypothesis NO_SE : forall ds zc flush, dinv ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 -> (ds_status ds <> FINISH_STATE \/ flush = Z_FINISH) ->
  snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) <> Z_STREAM_ERROR.
Hypothesis RC4 : forall ds zc flush, dinv ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  let rc := snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  rc = Z_BUF_ERROR \/ rc = Z_STREAM_ERROR \/ rc = Z_OK \/ rc = Z_STREAM_END.
Hypothesis ALL_IN : forall ds zc flush, dinv ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  let x1 := fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  let rc := snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  (rc = Z_OK \/ rc = Z_STREAM_END) -> Z.of_nat (length (cs_out_rev (ds_strm x1))) < zc_avail_out zc ->
  cs_next_in (ds_strm x1) = zlength (zc_input zc).
Hypothesis BUF_ERR : forall ds zc flush, dinv ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) = Z_BUF_ERROR -> ds_status ds <> FINISH_STATE ->
  0 < zc_avail_out zc -> zc_input zc = [].

(** next_in in the kit's layout: the pointer itself, or ni + 2^64 when there is no input *)
Definition NIof (ni : Z) (inb : list Z) : Z := if zlen inb =? 0 then ni + 2 ^ 64 else ni.

Lemma deflate_call : forall (O : list (ptr * Z)) (S ni no flush : Z) (d : dstate ptr) (inb w : list Z) (p1 p2 : list byte)
    (Kx : list (Z * Z))
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z),
  0 <= flush <= Z_BLOCK -> 0 < zlen w < 2 ^ 31 -> zlen inb < 2 ^ 31 ->
  (inb = [] \/ ni + zlen inb <= no \/ no + zlen w <= ni) ->
  disj_all ((S, S + ZSTREAM_PUB) :: (no, no + zlen w) :: (S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) Kx ->
  owned_in addr O ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of addr (dblocks d)) ->
  (inb = [] \/ (owned_in addr O [(ni, ni + zlen inb)] /\ disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) ni (zlen inb))
            \/ (bv_unsigned sp <= ni /\ ni + zlen inb < 2 ^ 63)) ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) no (zlen w) ->
  Forall (fun iv => owned_in addr O [iv] \/ bv_unsigned sp <= fst iv) Kx ->
  env c s m O sp tp lo ->
  rw_cells usegs m S (zs_head ni (zlen inb) (d_tin d) no (zlen w) (d_tout d) p1 p2) -> zrd addr dinv m S d ->
  bytes_at usegs m ni (gz_bytes inb) -> u8arr usegs m no (gz_bytes w) ->
  lo <= bv_unsigned sp - Z_DEFLATE_IN_STACK -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  implM usegs (mret (gd_deflate_of d inb (zlen w) flush)) s
    (gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] Kx (fun _ => O)
       (fun r _ m' a0' => let '(d', used, outb, rc) := r in
          a0' = gzw rc /\ in_int rc /\ 0 <= used <= zlen inb /\ zlen outb <= zlen w /\ dblocks d' = dblocks d
          /\ (exists p1' p2', rw_cells usegs m' S (zs_head (ni + used) (zlen inb - used) (d_tin d')
                                                          (no + zlen outb) (zlen w - zlen outb) (d_tout d') p1' p2'))
          /\ zrd addr dinv m' S d' /\ u8arr usegs m' no (gz_bytes (lput w 0 outb))
          /\ (flush <> Z_FINISH -> ds_status (dd_x d) <> FINISH_STATE -> ds_status (dd_x d') <> FINISH_STATE)
          /\ (ds_status (dd_x d') = FINISH_STATE -> (ds_status (dd_x d) <> FINISH_STATE \/ inb = []) -> used = zlen inb)
          /\ ((ds_status (dd_x d) <> FINISH_STATE \/ flush = Z_FINISH) -> rc = Z_OK \/ rc = Z_STREAM_END \/ rc = Z_BUF_ERROR)
          /\ ((rc = Z_OK \/ rc = Z_STREAM_END) -> zlen outb < zlen w -> used = zlen inb)
          /\ (rc = Z_BUF_ERROR -> ds_status (dd_x d) <> FINISH_STATE -> inb = [])))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (gzw flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_DEFLATE_PC) fc None m (seg_rom usegs)).
Proof.
  intros until lo. intros HFL HW HIN SEPIO DJ OW INPL WSEP KO ENV ZH ZRD SRC WIN LOSP SP16 FRM.
  unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOSP.
  destruct ZRD as (PR & DS & INV).
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI. pose proof (L_stk _ _ _ _ _ _ _ ENV) as STK.
  pose proof (L_relro _ _ _ _ _ _ _ ENV) as RC. pose proof (L_sp _ _ _ _ _ _ _ ENV) as SPB.
  pose proof (owned_in_bounds addr env L_heap L_pos _ _ _ _ _ _ _ _ ENV OW) as BND. unfold dblocks, fp_of in BND. cbn [map fst snd] in BND.
  apply Forall_cons_iff in BND. destruct BND as [(BS1 & BS2) BND]. cbn [fst snd] in BS1, BS2.
  apply Forall_cons_iff in BND. destruct BND as [(BO1 & BO2) BND]. cbn [fst snd] in BO1, BO2.
  apply Forall_cons_iff in BND. destruct BND as [(Bs1 & Bs2) BND]. cbn [fst snd] in Bs1, Bs2.
  apply Forall_cons_iff in BND. destruct BND as [(Bw1 & Bw2) BND]. cbn [fst snd] in Bw1, Bw2.
  apply Forall_cons_iff in BND. destruct BND as [(Bp1 & Bp2) BND]. cbn [fst snd] in Bp1, Bp2.
  apply Forall_cons_iff in BND. destruct BND as [(Bh1 & Bh2) BND]. cbn [fst snd] in Bh1, Bh2.
  apply Forall_cons_iff in BND. destruct BND as [(Bb1 & Bb2) _]. cbn [fst snd] in Bb1, Bb2.
  unfold ZSTREAM_SIZE, ZSTREAM_PUB in *.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (bytes_at_bound _ _ _ _ SRC) as SRCB. pose proof (u8arr_bound _ _ _ _ WIN) as WINB.
  unfold gz_bytes in SRCB, WINB. rewrite length_map in SRCB, WINB. fold (zlen inb) in SRCB. fold (zlen w) in WINB.
  assert (ZL0 : 0 <= zlen inb) by (unfold zlen; lia).
  set (inp := map (fun v => v mod 256) inb).
  assert (LINP : zlength inp = zlen inb) by (unfold inp, zlength, zlen; rewrite length_map; reflexivity).
  set (rest0 := gz_bytes w).
  assert (LR0 : Z.of_nat (length rest0) = zlen w) by (unfold rest0, gz_bytes, zlen; rewrite length_map; reflexivity).
  set (NI := NIof ni inb).
  set (zc := dcall (ds_strm (dd_x d)) inb (zlen w)).
  set (x0 := DeflateState.set_strm (dd_x d) (cstrm_of_call zc)).
  set (L := dlay_of addr S NI no d).
  assert (ENI : wz NI = wz ni).
  { unfold NI, NIof. destruct (zlen inb =? 0); [| reflexivity]. rewrite <- (wz_mod (ni + 2 ^ 64)).
    replace ((ni + 2 ^ 64) mod 2 ^ 64) with (ni mod 2 ^ 64) by (rewrite Z.add_mod, Z_mod_same_full, Z.add_0_r, Zmod_mod by lia; reflexivity).
    apply wz_mod. }
  assert (DIN : din m L inp).
  { unfold din. destruct (Z.eqb_spec (zlen inb) 0) as [E0|E0].
    - left. unfold inp. destruct inb; [reflexivity| unfold zlen in E0; cbn in E0; lia].
    - right. unfold L, dlay_of. cbn [dl_NI]. unfold NI, NIof. rewrite (proj2 (Z.eqb_neq _ _) E0).
      unfold inp. rewrite zb8_mod256. exact SRC. }
  assert (DOUT : dout m L rest0 (ds_strm x0)).
  { unfold dout, outv. unfold L, dlay_of, x0, zc. cbn [dl_NO ds_strm DeflateState.set_strm].
    unfold cstrm_of_call, dcall. cbn [cs_out_rev rev zb8 map length skipn app]. exact WIN. }
  assert (DREP0 : DREP m L x0).
  { split.
    - destruct PR as (p3 & resv & PR). exists p1, p2, p3, resv.
      unfold zs_call_cells. apply (proj2 (rw_cells_appU usegs m _ _ _)). split.
      + unfold L, dlay_of, x0, zc, cstrm_of_call, dcall, zstrm_of_cs. cbn [dl_S dl_NI dl_NO ds_strm DeflateState.set_strm
          cs_next_in cs_avail_in cs_total_in cs_out_rev cs_avail_out cs_total_out zc_input zc_avail_out zc_strm
          zs_total_in zs_total_out length Z.of_nat].
        rewrite Z.add_0_r, Z.add_0_r. rewrite ENI. fold inp. rewrite LINP. exact ZH.
      + cbn [cells_size csize Nat.add]. change (Z.of_nat 48) with 48.
        unfold L, dlay_of, x0, zc, cstrm_of_call, dcall, zstrm_of_cs. cbn [dl_S ds_strm DeflateState.set_strm
          cs_msg cs_data_type cs_adler zc_strm zs_msg zs_data_type zs_adler]. exact PR.
    - unfold x0. apply (DST_set_strm dsB m L (dd_x d) (cstrm_of_call zc)); [intros H; exact H|].
      unfold L, dlay_of. unfold dlay_of in DS. exact (DST_io _ _ _ _ _ _ _ _ _ _ _ _ DS). }
  (* the window and the input apart from the stream and its blocks, folded ([apart] is opaque to lia) *)
  assert (WS : apart no (zlen w) S 112 /\ apart no (zlen w) (addr (dd_s d)) 5968 /\ apart no (zlen w) (addr (dd_w d)) 65536
               /\ apart no (zlen w) (addr (dd_p d)) 65536 /\ apart no (zlen w) (addr (dd_h d)) 65536
               /\ apart no (zlen w) (addr (dd_b d)) 65536).
  { unfold dblocks, fp_of in WSEP. cbn [map fst snd disjoint_from] in WSEP. destruct WSEP as (W0 & W1 & W2 & W3 & W4 & W5 & _).
    unfold apart. split; [exact W0|]. split; [exact W1|]. split; [exact W2|]. split; [exact W3|]. split; [exact W4| exact W5]. }
  clear WSEP. destruct WS as (WS0 & WS1 & WS2 & WS3 & WS4 & WS5).
  assert (INF : (zlen inb = 0 /\ NI = ni + 2 ^ 64 /\ 0 <= ni)
                \/ (zlen inb <> 0 /\ NI = ni /\ 0 < ni /\ ni + zlen inb <= lo
                    /\ apart ni (zlen inb) S 112 /\ apart ni (zlen inb) (addr (dd_s d)) 5968 /\ apart ni (zlen inb) (addr (dd_w d)) 65536
                    /\ apart ni (zlen inb) (addr (dd_p d)) 65536 /\ apart ni (zlen inb) (addr (dd_h d)) 65536
                    /\ apart ni (zlen inb) (addr (dd_b d)) 65536 /\ apart ni (zlen inb) no (zlen w))
                \/ (zlen inb <> 0 /\ NI = ni /\ bv_unsigned sp <= ni /\ ni + zlen inb < 2 ^ 63)).
  { unfold NI, NIof. destruct (Z.eqb_spec (zlen inb) 0) as [E0|E0].
    - left. split; [exact E0|]. split; [reflexivity| lia].
    - right. destruct INPL as [E|[(OWI & DJI)|USR]].
      + exfalso. apply E0. rewrite E. reflexivity.
      + left. pose proof (owned_in_bounds addr env L_heap L_pos _ _ _ _ _ _ _ _ ENV OWI) as BI.
        apply Forall_cons_iff in BI. destruct BI as [(BI1 & BI2) _]. cbn [fst snd] in BI1, BI2.
        unfold dblocks, fp_of in DJI. cbn [map fst snd disjoint_from] in DJI.
        assert (IO0 : apart ni (zlen inb) no (zlen w)).
        { unfold apart. destruct SEPIO as [E|SEPIO]; [exfalso; apply E0; rewrite E; reflexivity| exact SEPIO]. }
        destruct DJI as (D0 & D1 & D2 & D3 & D4 & D5 & _). unfold apart. unfold apart in IO0.
        split; [exact E0|]. split; [reflexivity|]. split; [exact BI1|]. split; [exact BI2|].
        split; [exact D0|]. split; [exact D1|]. split; [exact D2|]. split; [exact D3|]. split; [exact D4|]. split; [exact D5| exact IO0].
      + right. destruct USR as (U1 & U2). split; [exact E0|]. split; [reflexivity|]. split; [exact U1| exact U2]. }
  clear SEPIO INPL.
  assert (BEL : dlay_below L lo (bv_unsigned sp)).
  { pose proof (L_loimg _ _ _ _ _ _ _ ENV) as LOI.
    assert (SIMG : dimg_S L) by (unfold dimg_S, L, dlay_of; cbn [dl_S]; pose proof (owned_in_img addr env L_img _ _ _ _ _ _ _ _ _ _ ENV OW) as OIm; lia).
    unfold dlay_below, dbel_S, dbel_NI. repeat split; try exact SIMG; unfold L, dlay_of; cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NI];
    destruct INF as [(I1 & I2 & I3)|[(I1 & I2 & I3 & I4 & _)|(I1 & I2 & I3 & I4)]]; rewrite ?I2; lia. }
  assert (IO : dio_sep L (zlength inp) (Z.of_nat (length rest0)) lo).
  { pose proof (owned_in_img addr env L_img _ _ _ _ _ _ _ _ _ _ ENV (Forall_inv_tail OW)) as NOIMG.
    rewrite LINP, LR0. unfold L, dlay_of.
    destruct INF as [(I1 & I2 & I3)|[(I1 & I2 & I3 & I4 & J0 & J1 & J2 & J3 & J4 & J5 & J6)|(I1 & I2 & I3 & I4)]];
      constructor; cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NI dl_NO]; rewrite ?I2;
      first [ exact WS0 | exact WS1 | exact WS2 | exact WS3 | exact WS4 | exact WS5
            | exact J0 | exact J1 | exact J2 | exact J3 | exact J4 | exact J5 | exact J6
            | unfold dsep_NI, apart; cbn [dl_NI]; lia ]. }
  clear INF.
  assert (WF : dcall_wf zc).
  { unfold dcall_wf, zc, dcall. cbn [zc_strm zc_avail_out zc_input]. fold inp.
    split; [exact (DINV_ZOK _ INV)|]. split; [lia|]. split; [rewrite LINP; lia| apply bytes_ok_mod256]. }
  assert (HIL : zlength (zc_input zc) < 2 ^ 31) by (unfold zc, dcall; cbn [zc_input]; fold inp; rewrite LINP; lia).
  assert (HAO : zc_avail_out zc < 2 ^ 31) by (unfold zc, dcall; cbn [zc_avail_out]; lia).
  pose proof (PATH (dd_x d) zc flush INV WF HFL HIL HAO) as PTH. fold x0 in PTH.
  pose proof (CORE (dd_x d) zc flush INV WF HFL HIL HAO) as CR. cbv zeta in CR. fold x0 in CR.
  unfold zc, dcall in PTH. cbn [zc_input] in PTH. fold inp in PTH. fold zc in CR.
  unfold gd_deflate_of, call_strm.
  change (DeflateState.set_strm (dd_x d) (cstrm_of_call (dcall (ds_strm (dd_x d)) inb (zlen w)))) with x0.
  destruct (deflate_core x0 flush) as [x1 rc] eqn:EDC. cbn [fst snd] in CR.
  destruct CR as (INV1 & RN1 & RN2 & RO1 & RO2 & RC1).
  unfold zc, dcall in RN1, RN2, RO1. cbn [zc_input zc_avail_out] in RN1, RN2, RO1. fold inp in RN1, RN2. rewrite LINP in RN1, RN2.
  assert (ROOM : (length (cs_out_rev (ds_strm (fst (deflate_core x0 flush)))) <= length rest0)%nat).
  { rewrite EDC. cbn [fst]. lia. }
  apply implM_ret.
  eapply evt_mono.
  { eapply (HDEFL L x0 flush inp rest0 lo ra sp gp tp t0 t1 t2 s0 s1 (wz S) (gzw flush) a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
    - exact DREP0.
    - exact DIN.
    - exact DOUT.
    - exact MI.
    - exact RC.
    - exact STK.
    - unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK. lia.
    - exact SP16.
    - exact BEL.
    - exact IO.
    - exact HFL.
    - rewrite EDC. exact PTH.
    - exact ROOM.
    - reflexivity.
    - unfold gzw. apply wz_mod. }
  rewrite EDC. cbn [fst snd].
  intros ms' POST. cbv beta.
  destruct POST as (u0 & u1 & u2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & STK' & DREP' & DIN' & DOUT').
  unfold L, dlay_of in MU'. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NO] in MU'. rewrite LR0 in MU'.
  unfold gz_post. do 15 eexists. exists F, fc, m'.
  split; [reflexivity|]. split; [exact FRM|].
  assert (MUO : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m').
  { eapply munch_weaken; [| exact MU']. intros y Hy.
    apply (sub_fp_of_in _ ((lo, bv_unsigned sp) :: (S, S + 112) :: (no, no + zlen w) :: fp_of addr (dblocks d))).
    - unfold dblocks, fp_of. cbn [map fst snd].
      apply Forall_cons; [exists (lo, bv_unsigned sp); split; [left; reflexivity| cbn; lia]|].
      apply Forall_cons; [exists (S, S + 112); split; [right; left; reflexivity| cbn; lia]|].
      apply Forall_cons; [exists (addr (dd_s d), addr (dd_s d) + 5968); split; [do 3 right; left; reflexivity| cbn; lia]|].
      apply Forall_cons; [exists (addr (dd_w d), addr (dd_w d) + 65536); split; [do 4 right; left; reflexivity| cbn; lia]|].
      apply Forall_cons; [exists (addr (dd_p d), addr (dd_p d) + 65536); split; [do 5 right; left; reflexivity| cbn; lia]|].
      apply Forall_cons; [exists (addr (dd_h d), addr (dd_h d) + 65536); split; [do 6 right; left; reflexivity| cbn; lia]|].
      apply Forall_cons; [exists (addr (dd_b d), addr (dd_b d) + 65536); split; [do 7 right; left; reflexivity| cbn; lia]|].
      apply Forall_cons; [exists (no, no + zlen w); split; [do 2 right; left; reflexivity| cbn; lia]| apply Forall_nil].
    - apply (owned_sub_fp addr O lo (bv_unsigned sp) _ OW). exact Hy. }
  destruct (L_own _ _ _ _ _ _ _ _ ENV MUO WM' MI') as [ENV' FR'].
  split; [exact ENV'|]. split; [exact FR'|].
  split.
  { assert (MU2 : munch [(lo, bv_unsigned sp); (S, S + 48); (S + 48, S + 112); (addr (dd_s d), addr (dd_s d) + 5968);
                         (addr (dd_w d), addr (dd_w d) + 65536); (addr (dd_p d), addr (dd_p d) + 65536);
                         (addr (dd_h d), addr (dd_h d) + 65536); (addr (dd_b d), addr (dd_b d) + 65536);
                         (no, no + zlen w)] m m').
    { eapply munch_weaken; [| exact MU']. intros y Hy. cbn [outside] in Hy |- *. lia. }
    apply (GzCall.disj_all_keeps usegs _ Kx m m' MU2 WM').
    pose proof (kept_off_stack addr env L_sep _ _ _ _ _ _ _ Kx ENV KO) as KS.
    unfold disj_all in DJ |- *. rewrite Forall_forall in DJ, KS |- *. intros [a b] Hin.
    specialize (DJ _ Hin). specialize (KS _ Hin). unfold dblocks, fp_of in DJ. cbn [map fst snd disjoint_from] in DJ, KS |- *.
    lia. }
  cbv beta iota.
  destruct DREP' as [ZS' ST']. destruct ZS' as (q1 & q2 & q3 & qr & ZS').
  unfold zs_call_cells in ZS'. apply rw_cells_appU in ZS'. destruct ZS' as [ZP' ZQ'].
  cbn [cells_size csize Nat.add] in ZQ'. change (Z.of_nat 48) with 48 in ZQ'.
  unfold L, dlay_of in ZP', ZQ', ST', DOUT'. cbn [dl_S dl_As dl_NI dl_NO] in ZP', ZQ', DOUT'.
  split; [unfold gzw; reflexivity|].
  split; [unfold in_int; lia|].
  split; [lia|].
  split; [unfold zlen in *; rewrite length_rev; lia|].
  split; [reflexivity|].
  split.
  { exists q1, q2. unfold zs_head, d_tin, d_tout, set_dx. cbn [dd_x].
    assert (EN : wz (NI + cs_next_in (ds_strm x1)) = wz (ni + cs_next_in (ds_strm x1))).
    { unfold NI, NIof. destruct (zlen inb =? 0); [| reflexivity].
      rewrite <- (wz_mod (ni + 2 ^ 64 + cs_next_in (ds_strm x1))), <- (wz_mod (ni + cs_next_in (ds_strm x1))). f_equal.
      replace (ni + 2 ^ 64 + cs_next_in (ds_strm x1)) with (ni + cs_next_in (ds_strm x1) + 1 * 2 ^ 64) by lia.
      apply Z_mod_plus_full. }
    rewrite EN in ZP'.
    replace (cs_avail_in (ds_strm x1)) with (zlen inb - cs_next_in (ds_strm x1)) in ZP' by lia.
    replace (cs_avail_out (ds_strm x1)) with (zlen w - zlen (rev (cs_out_rev (ds_strm x1)))) in ZP'
      by (unfold zlen in *; rewrite length_rev; lia).
    replace (Z.of_nat (length (cs_out_rev (ds_strm x1)))) with (zlen (rev (cs_out_rev (ds_strm x1)))) in ZP'
      by (unfold zlen; rewrite length_rev; reflexivity).
    exact ZP'. }
  split.
  { unfold zrd, set_dx. cbn [dd_x dd_s dd_w dd_p dd_h dd_b].
    split; [exists q3, qr; exact ZQ'|]. split; [unfold dlay_of; exact (DST_io _ _ _ _ _ _ _ _ _ _ _ _ ST')| exact INV1]. }
  split.
  { unfold dout, outv in DOUT'. rewrite gz_bytes_lput0 by (rewrite length_rev; unfold zlen in *; lia).
    rewrite length_rev. exact DOUT'. }
  cbn [dd_x set_dx].
  (* the flag's facts, posed only here: their disjunctions would make every lia above split *)
  pose proof (LIVE (dd_x d) zc flush INV WF HFL HIL HAO) as LV. fold x0 in LV.
  pose proof (FIN_ALL_IN (dd_x d) zc flush INV WF HFL HIL HAO) as FA. fold x0 in FA.
  pose proof (NO_SE (dd_x d) zc flush INV WF HFL HIL HAO) as NS. fold x0 in NS.
  pose proof (RC4 (dd_x d) zc flush INV WF HFL HIL HAO) as R4. cbv zeta in R4. fold x0 in R4.
  pose proof (ALL_IN (dd_x d) zc flush INV WF HFL HIL HAO) as AI. cbv zeta in AI. fold x0 in AI.
  pose proof (BUF_ERR (dd_x d) zc flush INV WF HFL HIL HAO) as BE. fold x0 in BE.
  rewrite EDC in LV, FA, NS, R4, AI, BE. cbn [fst snd] in LV, FA, NS, R4, AI, BE.
  unfold zc, dcall in FA, AI, BE. cbn [zc_input zc_avail_out] in FA, AI, BE. fold inp in FA, AI, BE.
  rewrite LINP in FA, AI.
  assert (INP0 : inp = [] <-> inb = []).
  { unfold inp. split; [apply map_eq_nil| intros ->; reflexivity]. }
  split; [intros NF NS0; exact (LV NS0 NF)|].
  split; [intros F1 H; apply FA; [exact F1| destruct H as [H|H]; [left; exact H| right; apply INP0; exact H]]|].
  split; [intros H; pose proof (NS H) as N; destruct R4 as [E|[E|[E|E]]];
          [right; right; exact E| contradiction| left; exact E| right; left; exact E]|].
  split; [intros H HL; apply AI; [exact H| unfold zlen in HL |- *; rewrite length_rev in HL; lia]|].
  intros H NS0. apply INP0. apply BE; [exact H| exact NS0| lia].
Qed.

End BridgeD.
