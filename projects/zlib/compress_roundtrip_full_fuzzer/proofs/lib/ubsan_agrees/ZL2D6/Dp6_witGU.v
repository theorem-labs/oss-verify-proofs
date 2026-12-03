(** * W5U.U.Dp6_witGU - the U twin (UBSan round-trip image RtImageU) of plain live                  (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(** * ZL2D6.Dp6_witG — deflate() at every deflateInit2 geometry, started from deflateInit2_'s own post: the geometry
    tops' producibility witness (mmap-port,           ;                  (b),            a NEW file beside
                's D6 G top, on             's word       ; the entry and the top stay             's).

    [deflate_in_after_initG]: given             's [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Dp6_stmtG.deflate_in_stmtG] (the D6 G top proves it), deflate()
    runs at every flush 0..5 on the state deflateInit2_ produced, at every wrapper (raw, zlib, gzip), windowBits 9..15,
    memLevel 1..9 (r2, after window JE: the model kit's [dFg_DD] H2 is 1..9; r1 c68d7499 had 5..9), level 0..9 and
    strategy 0..4.  Every MODEL hypothesis of the G statement is DISCHARGED here, from the state alone:
    - [DREPG] at the call's layout, from deflateInit2_'s [DREPqG] (Zr_dinitAnyG.dinit_postUG, stream part
      [zsGwG w]) and the caller's four stream stores ([zs_pub]): [drep_callW], IDcRT's [drep_call] at G;
    - [dszG] at (2^wb, 2^(ml+7), 2^(ml+6)): Zr_dmodelSG.dinitGSG_dsz;
    - the path [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Dp6_pathGU.defl_pathGU]:             's [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Dp6_pathiGU.defl_pathGU_intro] from the kit's [DD] (live
      RefDeflSafeI5b.dFg_DD) and [PATG6] at the init state ([dinitW_PATG6],               's DJunk6G.dinv6G_init text);
    - the room bound: [Dp6_pathiG.deflate_core_P2G] and RefDeflSafeI4.ST_dpost.
    The hypotheses left are the caller's: its stream stores, the input / output bytes, the harness facts (mem_inv,
    relro_clean, stk, sp) and the two layout facts ([dlay_belowG] / [dio_sepG]).  [dlay_belowG] follows from
    deflateInit2_'s own [dlay_ceilG] ([dlay_belowG_of_ceilW]); the layout facts at the G sizes are jointly satisfiable
    (Zg_geomSlice.geo_slice_all).  [deflate_in_after_init_wb9_ml5] / [_wb15_ml8]: the two named points.
    No axiom; NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr Mem Cells Ceiling.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P.Z_defl_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zr_dmodelSG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zr_dinit_tailSG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zr_dinitAnyG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import DeflateSafe RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI4 RefDeflSafeI5b.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_pat.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Dp6_pathGU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_pathiG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Dp6_pathiGU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Dp6_stmtG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
(* kitfix4 alias stage: Module DIn := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance expanded *)
(* kitfix4 alias stage: Module P6iG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_pathiG expanded *)
(* kitfix4 alias stage: Module P6iG2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Dp6_pathiGU expanded *)
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** ** 1. The call's layout and state (IDcRT's [dl_ioR] / [dc_state], here at G) *)
Definition dl_ioW (L : dlay) (ni no : Z) : dlay := mkDL (dl_S L) (dl_As L) (dl_Aw L) (dl_Ap L) (dl_Ah L) (dl_Ab L) ni no.

Definition dc_stateW (sa : deflate_state) (inp : list Z) (room : Z) : deflate_state :=
  set_strm sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.call_strm (ds_strm sa) inp room).

Lemma DSTG_ioW : forall m L s ni no, DSTG m L s -> DSTG m (dl_ioW L ni no) s.
Proof.
  intros m L s ni no [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay Hgeo].
  destruct L as [LS LAs LAw LAp LAh LAb LNI LNO]. unfold dl_ioW. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab].
  constructor; [exact HA| exact HB0| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap
               | exact Hdep| exact Hwin| exact Hprev| exact Hhead| exact Hpend| exact Hlens| | exact Hgeo].
  destruct Hlay. constructor; cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab] in *; assumption.
Qed.

(** Malloc_ifaceP.rw_cells_app's text without its section's Ceiling instance (its proof never reads it) *)
Lemma rw_cells_appW : forall segs (m : mem) A cs1 cs2,
  rw_cells segs m A (cs1 ++ cs2) <->
  rw_cells segs m A cs1 /\ rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros segs m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split.
  - intros [[[W1 W2] [B1 B2]] WR].
    pose proof (cells_bytes_length cs1 W1) as L1. rewrite L1 in B2.
    destruct WR as (HA & HN & HW).
    split; [split; [split; assumption|] | split; [split; assumption|]].
    + split; [lia|]. split; [lia|]. intros i Hi. apply HW. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (A + Z.of_nat (cells_size cs1) + i)%Z with (A + (Z.of_nat (cells_size cs1) + i))%Z by lia. apply HW. lia.
  - intros [[[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)]].
    pose proof (cells_bytes_length cs1 W1) as L1.
    split; [split; [split; assumption|] |].
    + split; [exact B1|]. rewrite L1. exact B2.
    + split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
      * apply HW1. lia.
      * replace (A + i)%Z with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1)))%Z by lia. apply HW2. lia.
Qed.

(** DREPG at the call from deflateInit2_'s private part and the caller's 48 public bytes (IDcRT.drep_call at G) *)
Lemma drep_callW : forall m L sa (inp : list Z) P Q room tin tout p1 p2,
  DREPqG m L sa (zstrm_of_cs (ds_strm sa)) ->
  rw_cells usegs m (dl_S L) (zs_pub P (Z.of_nat (length inp)) tin Q room tout p1 p2) ->
  tin = cs_total_in (ds_strm sa) -> tout = cs_total_out (ds_strm sa) ->
  DREPG m (dl_ioW L P Q) (dc_stateW sa inp room).
Proof.
  intros m L sa inp P Q room tin tout p1 p2 [(p3 & resv & ZQ) ST] ZP -> ->.
  split.
  - exists p1, p2, p3, resv.
    pose proof (proj2 (rw_cells_appW usegs m (dl_S L) _ _) (conj ZP ZQ)) as ZS.
    unfold dl_ioW, zs_call_cells, zs_priv_cells, dc_stateW, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.call_strm, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.dcall.
    cbn [dl_S dl_As dl_NI dl_NO ds_strm set_strm cstrm_of_call cs_next_in cs_avail_in cs_total_in
         cs_out_rev cs_avail_out cs_total_out cs_msg cs_data_type cs_adler length Z.of_nat app zstrm_of_cs].
    unfold zs_pub, zs_priv_cells in ZS. cbn [app] in ZS.
    cbn [zc_input zc_avail_out zc_strm zs_total_in zs_total_out zs_msg zs_data_type zs_adler zstrm_of_cs].
    unfold zlength. rewrite length_map.
    close_cells ZS.
  - apply DSTG_ioW. apply DSTxG_set_strm; [intros H; exact H| exact ST].
Qed.

(** ** 2. The model at deflateInit2_'s state *)
Lemma dinitW_DD : forall G w wb ml lv st, 0 <= w <= 2 -> 9 <= wb <= 15 -> 1 <= ml <= 9 -> 0 <= lv <= 9 ->
  0 <= st <= 4 -> DD (dinitGSG_of G w wb ml lv st).
Proof. intros G w wb ml lv st Hw Hb Hm Hl Hs. unfold dinitGSG_of. apply dFg_DD; lia. Qed.

(**               's DJunk6G.dinv6G_init text, at [dinitGSG_of] *)
Lemma dinitW_PATG6 : forall G w wb ml lv st, 0 <= w <= 2 -> 0 <= st <= 4 -> PATG6 (dinitGSG_of G w wb ml lv st).
Proof.
  intros G w wb ml lv st Hw Hs. unfold dinitGSG_of.
  constructor; cbn [dFg ds_strategy ds_wrap ds_status].
  - exact Hs.
  - left. exact Hw.
  - destruct (Z.eqb_spec w 2); [right; left | left]; reflexivity.
  - destruct (Z.eqb_spec w 2) as [E|E]; intros S; [unfold GZIP_STATE, INIT_STATE in S; discriminate S | lia].
  - destruct (Z.eqb_spec w 2) as [E|E]; intros S; [exact E | unfold GZIP_STATE, INIT_STATE in S; discriminate S].
Qed.

Lemma dinitW_zok : forall G w wb ml lv st, 0 <= w <= 2 -> zstrm_okP (zstrm_of_cs (ds_strm (dinitGSG_of G w wb ml lv st))).
Proof.
  intros G w wb ml lv st Hw. unfold dinitGSG_of, zstrm_okP.
  repeat split; cbn; try unfold crc32_init; try unfold adler32_init; try unfold Z_UNKNOWN; try lia;
    destruct (w =? 2); first [lia | (unfold crc32_init, adler32_init; lia)].
Qed.

(** deflateInit2_'s post names the stream's private part [zsGwG w]: it is the init state's own *)
Lemma zsGwG_dinitW : forall G w wb ml lv st, 0 <= w <= 2 ->
  zsGwG w = zstrm_of_cs (ds_strm (dinitGSG_of G w wb ml lv st)).
Proof.
  intros G w wb ml lv st Hw.
  assert (E : w = 0 \/ w = 1 \/ w = 2) by lia. destruct E as [->|[->| ->]]; reflexivity.
Qed.

Lemma dinitW_totals : forall G w wb ml lv st,
  cs_total_in (ds_strm (dinitGSG_of G w wb ml lv st)) = 0 /\ cs_total_out (ds_strm (dinitGSG_of G w wb ml lv st)) = 0.
Proof. intros. split; reflexivity. Qed.

Lemma bytes_mod_idW : forall l : list Z, Forall (fun x => 0 <= x < 256) l -> map (fun v => v mod 256) l = l.
Proof.
  induction l as [|a l IH]; intros H; [reflexivity|].
  inversion H as [|? ? Ha Hl]; subst. cbn [map]. rewrite (IH Hl). f_equal. apply Z.mod_small. exact Ha.
Qed.

Section WitCall.
  Variables (G : N -> Z -> Z) (w wb ml lv st : Z).
  Hypothesis Hw : 0 <= w <= 2.
  Hypothesis Hwb : 9 <= wb <= 15.
  Hypothesis Hml : 1 <= ml <= 9.
  Hypothesis Hlv : 0 <= lv <= 9.
  Hypothesis Hst : 0 <= st <= 4.
  Variables (inp : list Z) (room fl : Z).
  Hypothesis Hinp : Forall (fun b => 0 <= b < 256) inp.
  Hypothesis Hil : Z.of_nat (length inp) < 2 ^ 31.
  Hypothesis Hroom : 0 <= room < 2 ^ 31.
  Hypothesis Hfl : 0 <= fl <= Z_BLOCK.

  Local Notation d0 := (dinitGSG_of G w wb ml lv st).
  Local Notation zc := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.dcall (ds_strm d0) inp room).

  Lemma witW_zcwf : dcall_wf zc.
  Proof.
    unfold dcall_wf, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.dcall. cbn [zc_strm zc_avail_out zc_input]. rewrite (bytes_mod_idW inp Hinp).
    split; [exact (dinitW_zok G w wb ml lv st Hw)|]. split; [lia|]. split; [unfold zlength; lia|]. exact Hinp.
  Qed.

  Lemma witW_DD : DD d0. Proof. exact (dinitW_DD G w wb ml lv st Hw Hwb Hml Hlv Hst). Qed.
  Lemma witW_PAT : PATG6 d0. Proof. exact (dinitW_PATG6 G w wb ml lv st Hw Hst). Qed.

  (** the path at the init state's geometry:             's [defl_pathGU_intro] *)
  Lemma witW_path : defl_pathGU (2 ^ wb) (2 ^ (ml + 7)) (2 ^ (ml + 6)) inp fl
                      (deflate_core (dc_stateW d0 inp room) fl) (dc_stateW d0 inp room).
  Proof using G w wb ml lv st Hw Hwb Hml Hlv Hst inp room fl Hinp Hil Hroom Hfl.
    assert (HIL : zlength (zc_input zc) < 2 ^ 31).
    { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.dcall. cbn [zc_input]. rewrite (bytes_mod_idW inp Hinp). unfold zlength. lia. }
    assert (HAO : zc_avail_out zc < 2 ^ 31) by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.dcall; cbn [zc_avail_out]; lia).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Dp6_pathiGU.defl_pathGU_intro d0 zc fl witW_DD witW_zcwf witW_PAT Hfl HIL HAO) as PATH.
    destruct (dinitGSG_dsz G w wb ml lv st) as (E1 & E2 & E3).
    rewrite E1, E2, E3 in PATH.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.dcall in PATH. cbn [zc_input] in PATH. rewrite (bytes_mod_idW inp Hinp) in PATH.
    unfold dc_stateW, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.call_strm, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.dcall. rewrite (bytes_mod_idW inp Hinp).
    exact PATH.
  Qed.

  (** the room bound: the call writes at most avail_out bytes *)
  Lemma witW_room : forall rest0 : list byte, Z.of_nat (length rest0) = room ->
    (length (cs_out_rev (ds_strm (fst (deflate_core (dc_stateW d0 inp room) fl)))) <= length rest0)%nat.
  Proof using G w wb ml lv st Hw Hwb Hml Hlv Hst inp room fl Hinp Hil Hroom Hfl.
    intros rest0 LR.
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_pathiG.deflate_core_P2G d0 zc fl witW_DD witW_zcwf witW_PAT Hfl) as [_ HS].
    assert (HDD1 : DD (set_strm d0 (cstrm_of_call zc))) by (apply DD_set_strm; exact witW_DD).
    pose proof (ST_dpost (cstrm_of_call zc) (set_strm d0 (cstrm_of_call zc)) (C0OK'_of_call zc witW_zcwf) eq_refl
                  (proj1 HDD1) _ 0 HS ltac:(lia)) as DP.
    unfold dpost_ok in DP. cbv zeta in DP. destruct DP as (_ & _ & _ & _ & _ & O1 & A1 & _).
    change (ds_strm (set_strm d0 (cstrm_of_call zc))) with (cstrm_of_call zc) in O1.
    change (cs_out_rev (cstrm_of_call zc)) with (@nil Z) in O1.
    change (cs_avail_out (cstrm_of_call zc)) with room in O1.
    cbn [length Z.of_nat] in O1.
    unfold dc_stateW, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.call_strm. lia.
  Qed.
End WitCall.

(** ** 3. dlay_belowG from deflateInit2_'s own [dlay_ceilG] *)
Section Below.
  Context {CE__ : Ceiling}.

  Lemma dlay_belowG_of_ceilW : forall L wb ml P Q lo hi,
    dlay_ceilG L (Z.shiftl 1 wb) (Z.shiftl 1 (ml + 7)) (Z.shiftl 1 (ml + 6)) ->
    0 <= wb -> 0 <= ml + 6 ->
    alloc_ceiling <= lo -> 0x40000 <= lo -> hi <= dl_S L ->
    dlay_belowG (dl_ioW L P Q) (2 ^ wb) (2 ^ (ml + 7)) (2 ^ (ml + 6)) lo hi.
  Proof.
    intros L wb ml P Q lo hi (C1 & C2 & C3 & C4 & C5) Hw Hm CL L3 HS.
    rewrite !Z.shiftl_1_l in C2, C3, C4, C5.
    unfold dlay_belowG, dl_ioW. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab].
    lia.
  Qed.
End Below.

(** ** 4. deflate() from deflateInit2_'s state *)
Theorem deflate_in_after_initG : deflate_in_stmtG ->
  forall (G : N -> Z -> Z) (w wb ml lv st : Z),
  0 <= w <= 2 -> 9 <= wb <= 15 -> 1 <= ml <= 9 -> 0 <= lv <= 9 -> 0 <= st <= 4 ->
  forall (L : dlay) (inp : list Z) (room fl P Q : Z) (p1 p2 rest0 : list byte) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  (* deflateInit2_'s post (Zr_dinitAnyG.dinit_postUG), carried to [m] by the caller *)
  DREPqG m L (dinitGSG_of G w wb ml lv st) (zsGwG w) ->
  (* the caller's stream stores: next_in, avail_in, next_out, avail_out (totals as deflateInit2_ left them) *)
  rw_cells usegs m (dl_S L) (zs_pub P (Z.of_nat (length inp)) 0 Q room 0 p1 p2) ->
  Forall (fun b => 0 <= b < 256) inp -> Z.of_nat (length inp) < 2 ^ 31 -> 0 <= room < 2 ^ 31 ->
  Z.of_nat (length rest0) = room ->
  din m (dl_ioW L P Q) inp ->
  dout m (dl_ioW L P Q) rest0 (ds_strm (dc_stateW (dinitGSG_of G w wb ml lv st) inp room)) ->
  mem_inv usegs m -> relro_clean m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_DEFLATE_IN_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_belowG (dl_ioW L P Q) (2 ^ wb) (2 ^ (ml + 7)) (2 ^ (ml + 6)) lo (bv_unsigned sp) ->
  dio_sepG (dl_ioW L P Q) (2 ^ wb) (2 ^ (ml + 7)) (2 ^ (ml + 6)) (zlength inp) (Z.of_nat (length rest0)) lo ->
  0 <= fl <= Z_BLOCK ->
  evt usegs (deflate_in_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (dl_ioW L P Q)
               (2 ^ wb) (2 ^ (ml + 7)) (2 ^ (ml + 6))
               (fst (deflate_core (dc_stateW (dinitGSG_of G w wb ml lv st) inp room) fl))
               (snd (deflate_core (dc_stateW (dinitGSG_of G w wb ml lv st) inp room) fl)) inp rest0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_S L)) (wz fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_DEFLATE_PC) fc None m (seg_rom usegs)).
Proof.
  intros TOP G w wb ml lv st Hw Hwb Hml Hlv Hst L inp room fl P Q p1 p2 rest0 lo
         ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
         DRQ PUB BYT IL RM LR DIN DOUT MI RC STK LOSP SP16 BEL IO HFL.
  rewrite (zsGwG_dinitW G w wb ml lv st Hw) in DRQ.
  destruct (dinitW_totals G w wb ml lv st) as (T1 & T2).
  pose proof (drep_callW m L (dinitGSG_of G w wb ml lv st) inp P Q room 0 0 p1 p2 DRQ PUB (eq_sym T1) (eq_sym T2))
    as DREP0.
  pose proof (dszG_set_strm (dinitGSG_of G w wb ml lv st) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.call_strm (ds_strm (dinitGSG_of G w wb ml lv st)) inp room)
                _ _ _ (dinitGSG_dsz G w wb ml lv st)) as DSZ.
  pose proof (witW_path G w wb ml lv st Hw Hwb Hml Hlv Hst inp room fl BYT IL RM HFL) as PATH.
  pose proof (witW_room G w wb ml lv st Hw Hwb Hml Hlv Hst inp room fl BYT IL RM HFL rest0 LR) as ROOM.
  exact (TOP (dl_ioW L P Q) (2 ^ wb) (2 ^ (ml + 7)) (2 ^ (ml + 6)) (dc_stateW (dinitGSG_of G w wb ml lv st) inp room)
           fl inp rest0 lo ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_S L)) (wz fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
           s10 s11 t3 t4 t5 t6 F fc m
           DREP0 DSZ DIN DOUT MI RC STK LOSP SP16 BEL IO HFL PATH ROOM eq_refl eq_refl).
Qed.

(** ** 5. The two named points: windowBits 9 / memLevel 5 (WS 512, HS 4096, LB 2048) and the default 15 / 8 *)
Corollary deflate_in_after_init_wb9_ml5 : deflate_in_stmtG -> forall G w lv st,
  0 <= w <= 2 -> 0 <= lv <= 9 -> 0 <= st <= 4 ->
  forall L inp room fl P Q p1 p2 rest0 lo ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         t3 t4 t5 t6 F fc m,
  DREPqG m L (dinitGSG_of G w 9 5 lv st) (zsGwG w) ->
  rw_cells usegs m (dl_S L) (zs_pub P (Z.of_nat (length inp)) 0 Q room 0 p1 p2) ->
  Forall (fun b => 0 <= b < 256) inp -> Z.of_nat (length inp) < 2 ^ 31 -> 0 <= room < 2 ^ 31 ->
  Z.of_nat (length rest0) = room ->
  din m (dl_ioW L P Q) inp -> dout m (dl_ioW L P Q) rest0 (ds_strm (dc_stateW (dinitGSG_of G w 9 5 lv st) inp room)) ->
  mem_inv usegs m -> relro_clean m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_DEFLATE_IN_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_belowG (dl_ioW L P Q) 512 4096 2048 lo (bv_unsigned sp) ->
  dio_sepG (dl_ioW L P Q) 512 4096 2048 (zlength inp) (Z.of_nat (length rest0)) lo ->
  0 <= fl <= Z_BLOCK ->
  evt usegs (deflate_in_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (dl_ioW L P Q) 512 4096 2048
               (fst (deflate_core (dc_stateW (dinitGSG_of G w 9 5 lv st) inp room) fl))
               (snd (deflate_core (dc_stateW (dinitGSG_of G w 9 5 lv st) inp room) fl)) inp rest0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_S L)) (wz fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_DEFLATE_PC) fc None m (seg_rom usegs)).
Proof.
  intros TOP G w lv st Hw Hl Hs. intros.
  exact (deflate_in_after_initG TOP G w 9 5 lv st Hw ltac:(lia) ltac:(lia) Hl Hs L inp room fl P Q p1 p2 rest0 lo
           ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
           H H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14).
Qed.

Corollary deflate_in_after_init_wb15_ml8 : deflate_in_stmtG -> forall G w lv st,
  0 <= w <= 2 -> 0 <= lv <= 9 -> 0 <= st <= 4 ->
  forall L inp room fl P Q p1 p2 rest0 lo ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         t3 t4 t5 t6 F fc m,
  DREPqG m L (dinitGSG_of G w 15 8 lv st) (zsGwG w) ->
  rw_cells usegs m (dl_S L) (zs_pub P (Z.of_nat (length inp)) 0 Q room 0 p1 p2) ->
  Forall (fun b => 0 <= b < 256) inp -> Z.of_nat (length inp) < 2 ^ 31 -> 0 <= room < 2 ^ 31 ->
  Z.of_nat (length rest0) = room ->
  din m (dl_ioW L P Q) inp -> dout m (dl_ioW L P Q) rest0 (ds_strm (dc_stateW (dinitGSG_of G w 15 8 lv st) inp room)) ->
  mem_inv usegs m -> relro_clean m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_DEFLATE_IN_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_belowG (dl_ioW L P Q) 32768 32768 16384 lo (bv_unsigned sp) ->
  dio_sepG (dl_ioW L P Q) 32768 32768 16384 (zlength inp) (Z.of_nat (length rest0)) lo ->
  0 <= fl <= Z_BLOCK ->
  evt usegs (deflate_in_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (dl_ioW L P Q) 32768 32768 16384
               (fst (deflate_core (dc_stateW (dinitGSG_of G w 15 8 lv st) inp room) fl))
               (snd (deflate_core (dc_stateW (dinitGSG_of G w 15 8 lv st) inp room) fl)) inp rest0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_S L)) (wz fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_DEFLATE_PC) fc None m (seg_rom usegs)).
Proof.
  intros TOP G w lv st Hw Hl Hs. intros.
  exact (deflate_in_after_initG TOP G w 15 8 lv st Hw ltac:(lia) ltac:(lia) Hl Hs L inp room fl P Q p1 p2 rest0 lo
           ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
           H H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14).
Qed.

Corollary deflate_in_after_init_wb9_ml1 : deflate_in_stmtG -> forall G w lv st,
  0 <= w <= 2 -> 0 <= lv <= 9 -> 0 <= st <= 4 ->
  forall L inp room fl P Q p1 p2 rest0 lo ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         t3 t4 t5 t6 F fc m,
  DREPqG m L (dinitGSG_of G w 9 1 lv st) (zsGwG w) ->
  rw_cells usegs m (dl_S L) (zs_pub P (Z.of_nat (length inp)) 0 Q room 0 p1 p2) ->
  Forall (fun b => 0 <= b < 256) inp -> Z.of_nat (length inp) < 2 ^ 31 -> 0 <= room < 2 ^ 31 ->
  Z.of_nat (length rest0) = room ->
  din m (dl_ioW L P Q) inp -> dout m (dl_ioW L P Q) rest0 (ds_strm (dc_stateW (dinitGSG_of G w 9 1 lv st) inp room)) ->
  mem_inv usegs m -> relro_clean m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_DEFLATE_IN_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_belowG (dl_ioW L P Q) 512 256 128 lo (bv_unsigned sp) ->
  dio_sepG (dl_ioW L P Q) 512 256 128 (zlength inp) (Z.of_nat (length rest0)) lo ->
  0 <= fl <= Z_BLOCK ->
  evt usegs (deflate_in_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (dl_ioW L P Q) 512 256 128
               (fst (deflate_core (dc_stateW (dinitGSG_of G w 9 1 lv st) inp room) fl))
               (snd (deflate_core (dc_stateW (dinitGSG_of G w 9 1 lv st) inp room) fl)) inp rest0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_S L)) (wz fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_DEFLATE_PC) fc None m (seg_rom usegs)).
Proof.
  intros TOP G w lv st Hw Hl Hs. intros.
  exact (deflate_in_after_initG TOP G w 9 1 lv st Hw ltac:(lia) ltac:(lia) Hl Hs L inp room fl P Q p1 p2 rest0 lo
           ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
           H H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14).
Qed.
