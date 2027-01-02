(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zd/A_dcKitF.v (b5 (                ), seat of             ,           ), handed in in
                         NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts (A_dcKitF's frame numbers 208 -> 192 and its slot list follow in a second step:                       )
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*         (ASan arm 12's DCOPY, layer A, r0           ): the kit of deflateCopy's walks (DUA/Zd/A_dcF and after): the cell
   lists split field by field (the stepper finds a load's cell by its address) and deflateCopy's frame as its slots.
   zlib 1.4 (                 ): the ASan frame is 208 bytes (26 slots). BOTH image: the frame is 192 bytes (24 slots; both listing l.106942). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_diStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dikitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require Import A_dcCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_dcKitF () := KReplay.lz_vm "##D>I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3DUA2Zd9A_dcCells3dcs00C!t^15Logic9iff_transC9!t=[Lib4Step8rw_cellsC!u0[4D17b4DUAU6DAUImg5psegsC!vh;3appI!u-_5!v>$4cell00C<!u,d3Tr22Zd8A_dcKitF6dc_hdAK!u7;4list02K!u:k5!t8<3nat!zw/!sE71C!z1l4c_b8!umB1!w7v7dc_midA!u@m5c_b12!y2ztlAI!}M73and00C56Stdlib6ZArith6BinInt1Z3add!sC<6of_natC!yje:!~+$_size!#63=Z!#5fH!x\w>!#3x&_app5!|u3!vi%2eq01I!{^@0I!s_;!#6388eq_ind_r!sD83iffI4!wc&9micromega:ZM!s1';!wx%!uz$!tK4!|430K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op201K!uqA1!vX<8B!uJ&C!yI@CZ!sT$Checker_sou!w5?bool!#@w-!sF81!t@A=!t@0C!y}<4find!~}@1!|586!|S%!sB,7Classes?Relation!s6&;reflexivity!sTE=iff_R!sX&e".
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation sl := A_diStmt.sl.
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation asan_win := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win.
#[local] Abbreviation win_shad_rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng.

Lemma rw_cells_cons2A : forall m A c1 c2 cs,
  rw_cells psegs m A (c1 :: c2 :: cs) <-> rw_cells psegs m A [c1] /\ rw_cells psegs m (A + Z.of_nat (csize c1)) (c2 :: cs).
Proof.
  intros. change (c1 :: c2 :: cs) with ([c1] ++ (c2 :: cs)). rewrite Startup_kit.rw_cells_app. cbn [cells_size].
  rewrite Nat.add_0_r. reflexivity.
Qed.

Lemma zs_cellsA_split : forall m A z0 state za zf opq z1,
  rw_cells psegs m A (zs_cellsA z0 state za zf opq z1) <->
  rw_cells psegs m A [CB 56 z0] /\ rw_cells psegs m (A + 56) [C8 (Z_to_bv 64 state)]
  /\ rw_cells psegs m (A + 64) [C8 (Z_to_bv 64 za)] /\ rw_cells psegs m (A + 72) [C8 (Z_to_bv 64 zf)]
  /\ rw_cells psegs m (A + 80) [C8 (Z_to_bv 64 opq)] /\ rw_cells psegs m (A + 88) [CB 24 z1].
Proof.
  intros. unfold zs_cellsA. rewrite !rw_cells_cons2A. cbn [csize].
  change (Z.of_nat 56) with 56. change (Z.of_nat 8) with 8.
  replace (A + 56 + 8) with (A + 64) by lia. replace (A + 64 + 8) with (A + 72) by lia.
  replace (A + 72 + 8) with (A + 80) by lia. replace (A + 80 + 8) with (A + 88) by lia.
  reflexivity.
Qed.

(** the struct's first two fields (strm, status) *)
Lemma dc_cells_hd : forall m S c, rw_cells psegs m S (dc_cells c) ->
  rw_cells psegs m S [C8 (Z_to_bv 64 (c_strm c))] /\ rw_cells psegs m (S + 8) [C4 (Z_to_bv 64 (c_st c))].
Proof.
  intros m S c H. unfold dc_cells in H. apply rw_cells_cons2A in H. destruct H as [H0 H1].
  apply rw_cells_cons2A in H1. destruct H1 as [H1 _]. cbn [csize] in H1. change (Z.of_nat 8) with 8 in H1.
  split; [exact H0| exact H1].
Qed.

Lemma recast_CBA : forall (m : mem) A n bs cs, rw_cells psegs m A [CB n bs] -> cells_wf cs -> bs = cells_bytes cs ->
  cells_size cs = n -> rw_cells psegs m A cs.
Proof.
  intros m A n bs cs H W E Sz. eapply InitMem.rw_cells_recast; [exact H| exact W| |].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. symmetry. exact E.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact Sz.
Qed.

(** deflateCopy's carved frame as its 24 eight-byte slots (BOTH image: 192 bytes; the ASan 1.4 frame: 26 slots, 208 bytes) *)
Definition adc_slots (j : list byte) : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 0 8); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 8 8); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 16 8); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 24 8); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 32 8); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 40 8);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 48 8); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 56 8); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 64 8); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 72 8); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 80 8); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 88 8);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 96 8); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 104 8); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 112 8); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 120 8); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 128 8); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 136 8);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 144 8); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 152 8); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 160 8); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 168 8); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 176 8); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.sl j 184 8)]
   (* BOTH image: 24 slots, 192 bytes (the ASan 1.4 frame: 26 slots, 208 bytes) *).

Lemma adc_frame_split : forall (m : mem) A j,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 192 j] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A (adc_slots j).
Proof.
  intros m A j H.
  assert (L : length j = 192%nat) by (destruct H as [[WF _] _]; cbn [cells_wf cell_wf] in WF; tauto).
  eapply InitMem.rw_cells_recast; [exact H| | |].
  - unfold adc_slots. cbn [cells_wf cell_wf].
    repeat (split; [apply A_dikitF.sl_len; rewrite L; apply Nat.leb_le; reflexivity|]). exact I.
  - unfold adc_slots. cbn [cells_bytes cbytes]. rewrite !app_nil_r.
    repeat (rewrite A_dikitF.sl_cat by reflexivity).
    unfold sl, A_diStmt.sl. cbn [skipn]. apply firstn_all2. rewrite L. apply Nat.leb_le. reflexivity.
  - reflexivity.
Qed.

(** a hidden byte run carried across a munch *)
Lemma rw_CB_transportA : forall W (m m' : mem) A n bs,
  rw_cells psegs m A [CB n bs] -> munch W m m' -> wmono psegs m m' -> disjoint_from W A (Z.of_nat n) ->
  rw_cells psegs m' A [CB n bs].
Proof.
  intros W m m' A n bs H MU WM D. eapply rw_cells_transport; [exact H| exact MU| exact WM|].
  cbn [cells_size csize]. rewrite Nat.add_0_r. exact D.
Qed.

(** one cell of a list, at its offset *)
Lemma rw_cells_nthA : forall (m : mem) A pre c post,
  rw_cells psegs m A (pre ++ c :: post) -> rw_cells psegs m (A + Z.of_nat (cells_size pre)) [c].
Proof.
  intros m A pre c post H. apply Startup_kit.rw_cells_app in H. destruct H as [_ H].
  change (c :: post) with ([c] ++ post) in H. apply Startup_kit.rw_cells_app in H. exact (proj1 H).
Qed.

(** the struct's w_size (80) as its own cell *)
Lemma dc_cells_ws : forall (m : mem) S c, rw_cells psegs m S (dc_cells c) ->
  rw_cells psegs m (S + 80) [C4 (Z_to_bv 64 (c_ws c))].
Proof.
  intros m S c H. unfold dc_cells in H.
  exact (rw_cells_nthA m S [C8 (Z_to_bv 64 (c_strm c)); C4 (Z_to_bv 64 (c_st c)); CB 4 (c_b1 c);
                            C8 (Z_to_bv 64 (c_pb c)); CB 8 (c_b2 c); C8 (Z_to_bv 64 (c_po c));
                            C8 (Z_to_bv 64 (c_pn c)); CB 32 (c_b3 c)] _ _ H).
Qed.

(** zlib 1.4: the struct as three short runs around its two long byte runs: [0, 176) (strm .. strstart), [2904, 3008)
    (the three dyn_tree and the bytes between them), [5888, 5968) (sym_buf .. slid and the tail) *)
Definition dc_hdA (c : dcs) : list cell :=
  [C8 (Z_to_bv 64 (c_strm c)); C4 (Z_to_bv 64 (c_st c)); CB 4 (c_b1 c); C8 (Z_to_bv 64 (c_pb c)); CB 8 (c_b2 c);
   C8 (Z_to_bv 64 (c_po c)); C8 (Z_to_bv 64 (c_pn c)); CB 32 (c_b3 c); C4 (Z_to_bv 64 (c_ws c)); CB 12 (c_b4 c);
   C8 (Z_to_bv 64 (c_win c)); CB 8 (c_b5 c); C8 (Z_to_bv 64 (c_prv c)); C8 (Z_to_bv 64 (c_hd c)); CB 4 (c_b6 c);
   C4 (Z_to_bv 64 (c_hs c)); CB 36 (c_b7 c); C4 (Z_to_bv 64 (c_ss c))].
Definition dc_midA (c : dcs) : list cell :=
  [C8 (Z_to_bv 64 (c_ld c)); CB 16 (c_b9 c); C8 (Z_to_bv 64 (c_dd c)); CB 16 (c_b10 c); C8 (Z_to_bv 64 (c_bd c));
   CB 48 (c_b11 c)].
Definition dc_tlA (c : dcs) : list cell :=
  [C8 (Z_to_bv 64 (c_sb c)); C4 (Z_to_bv 64 (c_lb c)); C4 (Z_to_bv 64 (c_sn c)); CB 28 (c_b13 c);
   C4 (Z_to_bv 64 (c_ins c)); CB 16 (c_b14 c); C8 (Z_to_bv 64 (c_hw c)); C4 (Z_to_bv 64 (c_sld c)); CB 4 (c_b15 c)].

(*           speed (   ), as the ASan A_dcKitF: the five-way split as one lemma over abstract lists, applied by iff_trans
   (was `rewrite !Startup_kit.rw_cells_app` on the concrete cells, 6.75 s in one sentence) *)
Lemma rw_cells_app5A : forall segs (m : mem) A a b c d e,
  rw_cells segs m A (a ++ b ++ c ++ d ++ e) <->
  rw_cells segs m A a /\ rw_cells segs m (A + Z.of_nat (cells_size a)) b
  /\ rw_cells segs m (A + Z.of_nat (cells_size a) + Z.of_nat (cells_size b)) c
  /\ rw_cells segs m (A + Z.of_nat (cells_size a) + Z.of_nat (cells_size b) + Z.of_nat (cells_size c)) d
  /\ rw_cells segs m (A + Z.of_nat (cells_size a) + Z.of_nat (cells_size b) + Z.of_nat (cells_size c)
                        + Z.of_nat (cells_size d)) e.
Proof. intros segs m A a b c d e. rewrite !Startup_kit.rw_cells_app. reflexivity. Qed.

Lemma dc_cells_split3 : forall (m : mem) A c,
  rw_cells psegs m A (dc_cells c) <->
  rw_cells psegs m A (dc_hdA c) /\ rw_cells psegs m (A + 176) [CB 2728 (c_b8 c)]
  /\ rw_cells psegs m (A + 2904) (dc_midA c) /\ rw_cells psegs m (A + 3008) [CB 2880 (c_b12 c)]
  /\ rw_cells psegs m (A + 5888) (dc_tlA c).
Proof.
  ltac2:(KReplay.run1z (kr_t_A_dcKitF ()) [] "#%K,p%1p%2p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/%O1O1g002;Q10Q11Q!s>'pB1000g002]S15g003;g004Kg004jS16g0065S17f2f1g007ES18g007bS19g008lS1:f0O1Q18Q!s8$:FS1;!s1&fS1<g00<0S1=Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%4g00<O!$,W+!s$~!s$~!s$3S1>!sKE!s$~!s$6S1?!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$DS1@g00<nS1Af0O1O2g00>=S1BQ19O1O3S1C!$jr'>]S1D!$k++Q1;!s+$<!#fPU!s%~!s%~!s%~!s%~!s%N@!yGE!s$~!s$~!s${S1Eg00@8S1F!|M%Q!|H-Gg00AHS1H!sA$3!s$&4g00BbS1IQ16Q!$u$$Q!$tk$O4S1JQ!s?,g00C=S1Kf1g00CZS1Lg00D:S1M!sW'1S1NO1O2S1OQ1CO4!sc-Q1KQ1OQ1LQ1MQ1C!t}$2S1PQ!}y%!sR5P!sR'!sF%!sV&QQ1GO4!sO0Q!sO'G!sK%Q!uW&4O2!s$%!t$$J!t-1!u:$EHS1R!$xt1EfS1SQ1S!s7$3!uJ%TO1S1UO1S1V!w/,WO2!uZ6f1Q!sy0!sq+SQ!sc%S1X!ww1YO2!uz:!sr3!s{2!t_$ZO!xp4[O2!vC3!sp<!s%%!sk4O1S1\!vh6g00FK!y;1Q1C!u5&Q1G!sW'8g00GmS1]g00HGS1^Q1?!sd$HfS1_Q1^Q1NQ1?O3Q1]!s4$@O2Q!s?&M!#7n,@Q1Af1!{-1O1Q1@!s`,>!s`0Df2O1O1Q1>!sH,E!t&9EQ1Ff3!t&5EO3g00I@S1`!sZ$?Q1^g00I^S1a!wf,7f6Q1:f5!|4%b!s?-Q1Kf6Q1L!}6%S1c!uF35!}N3d!xg/7!{:$c!{:'d!wU$2S1eQ1D!t=%!sR3e!|7,5!x''fO2S1g!ud3!tH4h!y<+!sq%g!sq'h!sm%i!xr%5!|\4!ug6WO2S1jQ!uD5f6Q1YO2S1k!u9:f6Q1[O2S1lQ!t`2f6Q!zF'!tR0S1mO2i201npB0120Q!wr&@!s+$a!tq;LQ1?!vl%n!tv$S1o!vk3n!x$-p!w9<pQ!w$%q!u#3Q1qQ!vT:mO2!t{1>!t{4!t\8!#;L$2S1r!t]+S1s!sP3r!u--t!td5t!tdLE!td:!t@8Q1>!tA%u!tA5u!t`+!tEA5Q1Bg00J7S1vO1g00JcS1wQ!s3&KCQ15f!t2$xg00KaS1yQ15!sB$L?S1zg00LcS1{!s;'MNS1|g00MmS1}Q1}g00NMS1~g00NmS!t?$g00OXS21!s1%P;!tR$3O2S22g00P^S23!s9$YO2O3S24g00QAS25Q!sY$!s+'2Q!sM&WO2O3!s3'!#8J1!s+2T!#6g4O1S26O2!#<w%QhS27O7g00RHQ!uK&Q1~O2S28g00Rjf0f2Q1]g00S\S29g00T<S2:!#59$!s6%\f0f2O2Q2:O3dg00UH!u_%Ugf1O3O4S2;i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!wy$4!u^$_!s+$Kf0!~:%2<!xb$!s6$WO2Q!uI%pB1124f0f6O1i257__arith!s{$!sj-!w1%!sg&5!sg/g00VES2=!sO$k!s+$!#7&,8f7Q1:f6!{y$2>!s?-Q1Kf7!so%!#6{16!#8?14S2?!sx/0Q1D!sx%!su20!xJ:3!x;3@O2S2A!#6y2!tF2S2B!|=+8Q1KQ2A!#=86!#>i02C!|Z%6!#752!ur%!u?0!ux&!wb$D!uJ;7!#6v$2EQ!t]2f7Q1\O2S2F!t>4O2i261z!xy$6!}t%!}b$Q!}j&Q1xQ!}Y&Q1z!{&,|Q!}E$Q1~Q!~T%!|U3[!||%GQ!|w,4!sB&2@!|/%Q27O7Q28Q2;!zx%!zl%!zc%!z[9!uV$H!w$$<!sn&!zT+7O1!zI1l!zB$k!sN&Q!z6%2E!z639f8Q1:f7!z6%I!s?-Q1Kf8!z687!z65J!s_5!#D:%!t$&K!tA/0!yh3!sx2S2L!x1+!su$0Q!yF'7!yF4!u&$!tO%!t40!tU&!vS$MQ!sx38!y'&N!s{4S2O!#7w%!y%p\!wM%!s?+G!x~'C!x~\\!#3o$2H!sk&!x{+8!x{22F!sN$E!sN&!x{'N!x{3:f9Q1:f8!wy%P!s?-Q1Kf9!x{88!x{5Q!s_5!x{&!t$&R!sG5[!t$0!y'$!t$6S!tw+0Q1H!su%!x{0!u&$!tO%!t4%!sY,!t7&!#Ba%!sa0!x^'g00Vap-0Q1ag00WOQ2OO4!vY$M!vY$f0O6i271H!v|$7!s@$D!|p$f0O6!s;,1jQ26!s;1!#H|34!uT21f0O6!#Fy%4O1O1f1!s6&!w61!s^52!sN&:!s^&3O6i282E4!tJ$8i292E3!s2$9i2:2E!yj%:i2;2E!y>%;O5i2<1c!u|$<i2=1A!s1$=i2>1m!s1$>o").
Qed.

(** ** zlib 1.4: the kit of the success piece's seven cuts (A_dcOk1F .. A_dcOk7F). A cut's statement carries ONE
    cumulative `munch L m0 m` from the piece's entry memory m0: the stack window below the frame, that window's
    shadow, then application-memory ranges. The lemmas carry a fact about m0 across it. *)
Lemma or_swA : forall A B : Prop, A \/ B -> B \/ A.
Proof. intros A B [H|H]; [right|left]; exact H. Qed.

Definition adc_amem2 (a b : Z) : Prop := (0 <= a /\ b <= SHB) \/ (HIGHMEM_LO <= a /\ b <= 2 ^ 47).

(** cells inside an application-memory region [R0, R0 + len) that is off the stack and apart from every range of L *)
Lemma rw_cumA : forall (L : list (Z * Z)) (m m' : mem) A cs R0 len lo sp SVW,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch ((sp - 192 - 4096, sp - 192) :: (SVW, SVW + 512) :: L) m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
  R0 <= A -> A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) <= R0 + len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng R0 len -> (R0 + len <= lo \/ sp <= R0) -> lo + 192 + 4096 <= sp ->
  2147450880 <= SVW /\ SVW + 512 <= 17594333495296 ->
  Forall (fun r => R0 + len <= fst r \/ snd r <= R0) L -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' A cs.
Proof.
  intros L m m' A cs R0 len lo sp SVW H MU WM L0 L1 AM OF LO SV FA.
  eapply rw_cells_transport; [exact H| exact MU| exact WM|]. clear H MU WM.
  unfold amem_rng, HIGHMEM_LO, SHB in AM.
  cbn [disjoint_from]. split; [lia|]. split; [lia|].
  induction FA as [|[a b] L' HA FA' IH]; cbn [disjoint_from]; [exact I|].
  split; [| exact IH]. cbn [fst snd] in HA. lia.
Qed.

(** the frame, above the stack window, when every range of L is off the stack *)
Lemma fr_cumA : forall (L : list (Z * Z)) (m m' : mem) cs sp lo SVW,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 192) cs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch ((sp - 192 - 4096, sp - 192) :: (SVW, SVW + 512) :: L) m m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) = 192 -> SVW + 512 <= sp - 192 -> lo + 192 + 4096 <= sp ->
  Forall (fun r => snd r <= lo \/ sp <= fst r) L -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (sp - 192) cs.
Proof.
  intros L m m' cs sp lo SVW H MU WM SZ SV LO FA.
  eapply rw_cells_transport; [exact H| exact MU| exact WM|]. rewrite SZ. clear H MU WM SZ.
  cbn [disjoint_from]. split; [lia|]. split; [lia|].
  induction FA as [|[a b] L' HA FA' IH]; cbn [disjoint_from]; [exact I|].
  split; [| exact IH]. cbn [fst snd] in HA. lia.
Qed.

(** shadow bytes, apart from the stack window's shadow, when every range of L is application memory *)
Lemma u8ro_cumA : forall (L : list (Z * Z)) (m m' : mem) A bs len sp SVW,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A bs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch ((sp - 192 - 4096, sp - 192) :: (SVW, SVW + 512) :: L) m m' ->
  Z.of_nat (length bs) = len -> 2147450880 <= A -> A + len <= 17594333495296 -> 17594333495296 <= sp - 192 - 4096 ->
  (A + len <= SVW \/ SVW + 512 <= A) -> Forall (fun r => adc_amem2 (fst r) (snd r)) L -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' A bs.
Proof.
  intros L m m' A bs len sp SVW H MU EL A0 A1 SW AV FA.
  unfold u8ro in *. eapply bytes_at_transport; [exact H| exact MU|]. rewrite EL. clear H MU EL.
  cbn [disjoint_from]. split; [lia|]. split; [lia|].
  induction FA as [|[a b] L' HA FA' IH]; cbn [disjoint_from]; [exact I|].
  split; [| exact IH]. unfold adc_amem2, HIGHMEM_LO, SHB in HA. cbn [fst snd] in HA. lia.
Qed.

(** the zero shadow of an application-memory range that is apart from the stack window *)
Lemma shz0_cumA : forall (L : list (Z * Z)) (m m' : mem) X k sp SVW,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m X k -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch ((sp - 192 - 4096, sp - 192) :: (SVW, SVW + 512) :: L) m m' ->
  0 <= X -> 0 < k -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng X k -> SVW = Z.shiftr (sp - 192 - 4096) 3 + 2147450880 -> sp mod 16 = 0 ->
  17594333495296 <= sp - 192 - 4096 -> sp <= 2 ^ 47 -> (X + k <= sp - 192 - 4096 \/ sp - 192 <= X) ->
  Forall (fun r => adc_amem2 (fst r) (snd r)) L -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' X k.
Proof.
  intros L m m' X k sp SVW H MU X0 K0 AX ESVW SP16 SPL SPH SEP FA.
  unfold shz0, u8ro in *. eapply bytes_at_transport; [exact H| exact MU|]. clear H MU.
  rewrite repeat_length.
  assert (NV : Z.of_nat (nshz X k) = (X + k - 1) / 8 - X / 8 + 1).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id; [lia|]. Z.div_mod_to_equations. lia. }
  rewrite NV. clear NV. subst SVW.
  unfold shadow_of, amem_rng, HIGHMEM_LO, SHB in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  assert (B0 : 2147450880 <= X / 8 + 2147450880
               /\ X / 8 + 2147450880 + ((X + k - 1) / 8 - X / 8 + 1) <= 17594333495296)
    by (Z.div_mod_to_equations; lia).
  cbn [disjoint_from]. split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  clear - FA B0. induction FA as [|[a b] L' HA FA' IH]; cbn [disjoint_from]; [exact I|].
  split; [| exact IH]. unfold adc_amem2, HIGHMEM_LO, SHB in HA. cbn [fst snd] in HA. lia.
Qed.

(** cells in a region apart from every range of a munch (the stores of one cut) *)
Lemma rw_locA : forall (L : list (Z * Z)) (m m' : mem) A cs R0 len,
  rw_cells psegs m A cs -> munch L m m' -> wmono psegs m m' -> R0 <= A -> A + Z.of_nat (cells_size cs) <= R0 + len ->
  Forall (fun r => R0 + len <= fst r \/ snd r <= R0) L -> rw_cells psegs m' A cs.
Proof.
  intros L m m' A cs R0 len H MU WM L0 L1 FA.
  eapply rw_cells_transport; [exact H| exact MU| exact WM|]. clear H MU WM.
  induction FA as [|[a b] L' HA FA' IH]; cbn [disjoint_from]; [exact I|].
  split; [| exact IH]. cbn [fst snd] in HA. lia.
Qed.

(** cells in an application-memory region, across a memcpy into a run [D, D + n) of a buffer [Db, Db + Dl) the region
    is apart from *)
Lemma rw_mcR : forall (m m' : mem) A cs R0 len D n Db Dl spw spc SVW,
  rw_cells psegs m A cs -> munch [(D, D + n); (spw, spc); (SVW, SVW + 512)] m m' -> wmono psegs m m' ->
  R0 <= A -> A + Z.of_nat (cells_size cs) <= R0 + len -> Db <= D -> D + n <= Db + Dl ->
  amem_rng R0 len -> (R0 + len <= Db \/ Db + Dl <= R0) -> (R0 + len <= spw \/ spc <= R0) ->
  2147450880 <= SVW /\ SVW + 512 <= 17594333495296 -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs R0 len D n Db Dl spw spc SVW H MU WM L0 L1 D0 D1 AM AD AS SV.
  unfold amem_rng, HIGHMEM_LO, SHB in AM.
  eapply rw_cells_transport; [exact H| exact MU| exact WM|]. cbn [disjoint_from].
  repeat split; try exact I; lia.
Qed.

Lemma outside_inA : forall (L : list (Z * Z)) a b x, In (a, b) L -> outside L x -> ~ (a <= x < b).
Proof.
  induction L as [|[lo hi] L IH]; intros a b x HI HO; [destruct HI|].
  cbn [outside] in HO. destruct HO as [H1 H2]. destruct HI as [E|HI].
  - injection E as E1 E2. subst lo hi. exact H1.
  - exact (IH a b x HI H2).
Qed.

Lemma outside_snocA : forall (L : list (Z * Z)) r x, outside (L ++ [r]) x -> outside L x.
Proof.
  induction L as [|[lo hi] L IH]; intros r x HO; [exact I|].
  cbn [app outside] in HO |- *. destruct HO as [H1 H2]. split; [exact H1| exact (IH r x H2)].
Qed.

(** the cumulative munch across one more memcpy, into a run of a buffer the list names *)
Lemma munch_stepA : forall (L : list (Z * Z)) (m0 m m1 : mem) D n a b SVW Db De,
  munch ((a, b) :: (SVW, SVW + 512) :: L) m0 m ->
  munch [(D, D + n); (a, b); (SVW, SVW + 512)] m m1 ->
  In (Db, De) L -> Db <= D -> D + n <= De ->
  munch ((a, b) :: (SVW, SVW + 512) :: L) m0 m1.
Proof.
  intros L m0 m m1 D n a b SVW Db De MU0 MU1 HI L0 L1.
  eapply munch_trans; [exact MU0|]. eapply munch_weaken; [| exact MU1].
  intros x HO. cbn [outside] in HO |- *. destruct HO as (H1 & H2 & H3).
  pose proof (outside_inA L Db De x HI H3) as H4.
  split; [lia|]. split; [exact H1|]. split; [exact H2| exact I].
Qed.

(** the cumulative list grown by one range at its end *)
Lemma munch_snocA : forall (L : list (Z * Z)) (m0 m : mem) a b SVW r,
  munch ((a, b) :: (SVW, SVW + 512) :: L) m0 m -> munch ((a, b) :: (SVW, SVW + 512) :: (L ++ [r])) m0 m.
Proof.
  intros L m0 m a b SVW r MU. eapply munch_weaken; [| exact MU].
  intros x HO. cbn [outside] in HO |- *. destruct HO as (H1 & H2 & H3).
  split; [exact H1|]. split; [exact H2| exact (outside_snocA L r x H3)].
Qed.

(** the run [o, o + n) of a byte cell, as its own cell (a memcpy's destination inside a buffer) *)
Lemma CB_subA : forall (m : mem) A N J o n, rw_cells psegs m A [CB N J] -> 0 <= o -> 0 <= n -> o + n <= Z.of_nat N ->
  rw_cells psegs m (A + o) [CB (Z.to_nat n) (firstn (Z.to_nat n) (skipn (Z.to_nat o) J))].
Proof.
  intros m A N J o n H O0 N0 LE.
  pose proof (rw_cells_split_CB psegs m A [] N J [] [Z.to_nat o; Z.to_nat n; (N - Z.to_nat o - Z.to_nat n)%nat] H
                ltac:(cbn [sum_nat]; lia)) as H3.
  cbn [app mk_CB_cells] in H3.
  pose proof (rw_cells_nthA m A [CB (Z.to_nat o) (firstn (Z.to_nat o) J)] _ _ H3) as H4.
  cbn [cells_size csize] in H4. rewrite Nat.add_0_r in H4. rewrite Z2Nat.id in H4 by lia. exact H4.
Qed.

Lemma CB_sub0A : forall (m : mem) A N J n, rw_cells psegs m A [CB N J] -> 0 <= n -> n <= Z.of_nat N ->
  rw_cells psegs m A [CB (Z.to_nat n) (firstn (Z.to_nat n) J)].
Proof.
  intros m A N J n H N0 LE.
  pose proof (CB_subA m A N J 0 n H ltac:(lia) N0 ltac:(lia)) as X.
  rewrite Z.add_0_r in X. change (Z.to_nat 0) with 0%nat in X. cbn [skipn] in X. exact X.
Qed.

(** the buffer after a memcpy into its run [o, o + n): the old bytes with the run written in *)
Lemma CB_blitA : forall (m m' : mem) A N J o n src len spw spc SVW,
  rw_cells psegs m A [CB N J] ->
  munch [(A + o, A + o + n); (spw, spc); (SVW, SVW + 512)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (A + o) [CB (Z.to_nat n) src] ->
  0 <= o -> 0 <= n -> o + n <= Z.of_nat N -> Z.of_nat N = len ->
  amem_rng A len -> (A + len <= spw \/ spc <= A) -> 2147450880 <= SVW /\ SVW + 512 <= 17594333495296 ->
  rw_cells psegs m' A [CB N (bblit J o src)].
Proof.
  intros m m' A N J o n src len spw spc SVW H MU WM HS O0 N0 LE EN AM AS SV.
  unfold amem_rng, HIGHMEM_LO, SHB in AM.
  assert (LJ : length J = N) by (destruct H as [[WF _] _]; cbn [cells_wf cell_wf] in WF; tauto).
  assert (LS : length src = Z.to_nat n) by (destruct HS as [[WF _] _]; cbn [cells_wf cell_wf] in WF; tauto).
  destruct H as [[_ HB] HW]. destruct HS as [[_ HSB] _].
  cbn [cells_bytes cbytes] in HB, HSB. rewrite app_nil_r in HB, HSB.
  cbn [cells_size csize] in HW. rewrite Nat.add_0_r in HW.
  assert (E1 : length (firstn (Z.to_nat o) J) = Z.to_nat o) by (apply firstn_length_le; lia).
  (* the old bytes: the run before o, and the run from o + n on *)
  pose proof HB as HB1. rewrite <- (firstn_skipn (Z.to_nat o) J) in HB1. apply bytes_at_app in HB1.
  destruct HB1 as [HB1 _].
  pose proof HB as HB3. rewrite <- (firstn_skipn (Z.to_nat o + Z.to_nat n) J) in HB3. apply bytes_at_app in HB3.
  destruct HB3 as [_ HB3].
  assert (E3 : length (firstn (Z.to_nat o + Z.to_nat n) J) = (Z.to_nat o + Z.to_nat n)%nat)
    by (apply firstn_length_le; lia).
  rewrite E3 in HB3.
  assert (L3 : length (skipn (Z.to_nat o + Z.to_nat n) J) = (N - (Z.to_nat o + Z.to_nat n))%nat)
    by (rewrite skipn_length; lia).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [| exact I]. rewrite bblit_len by lia. exact LJ.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. unfold bblit. rewrite LS.
    apply bytes_at_app. split.
    + eapply bytes_at_transport; [exact HB1| exact MU|]. rewrite E1. cbn [disjoint_from].
      repeat split; try exact I; lia.
    + rewrite E1. apply bytes_at_app. split.
      * replace (A + Z.of_nat (Z.to_nat o)) with (A + o) by lia. exact HSB.
      * rewrite LS.
        replace (A + Z.of_nat (Z.to_nat o) + Z.of_nat (Z.to_nat n)) with (A + Z.of_nat (Z.to_nat o + Z.to_nat n)) by lia.
        eapply bytes_at_transport; [exact HB3| exact MU|]. rewrite L3. cbn [disjoint_from].
        repeat split; try exact I; lia.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact (wr_at_transport psegs m m' _ _ HW WM).
Qed.

Lemma CB_blit0A : forall (m m' : mem) A N J n src len spw spc SVW,
  rw_cells psegs m A [CB N J] ->
  munch [(A, A + n); (spw, spc); (SVW, SVW + 512)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' A [CB (Z.to_nat n) src] ->
  0 <= n -> n <= Z.of_nat N -> Z.of_nat N = len ->
  amem_rng A len -> (A + len <= spw \/ spc <= A) -> 2147450880 <= SVW /\ SVW + 512 <= 17594333495296 ->
  rw_cells psegs m' A [CB N (bblit J 0 src)].
Proof.
  intros m m' A N J n src len spw spc SVW H MU WM HS N0 LE EN AM AS SV.
  eapply (CB_blitA m m' A N J 0 n src len spw spc SVW);
    [exact H | rewrite !Z.add_0_r; exact MU | exact WM | rewrite Z.add_0_r; exact HS | lia | exact N0 | lia | exact EN
    | exact AM | exact AS | exact SV].
Qed.

(** `sll 32 ; srl 31` of a 31-bit value: twice it *)
Lemma sl32_sr31A : forall x, 0 <= x < 2 ^ 31 -> Z.shiftr (Z.land (Z.shiftl x 32) 18446744073709551615) 31 = 2 * x.
Proof.
  intros x Hx. rewrite Z.shiftl_mul_pow2 by lia. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia.
  rewrite Z.mod_small by (change (2 ^ 32) with 4294967296; change (2 ^ 64) with 18446744073709551616; lia).
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 32) with (2 * 2 ^ 31). rewrite Z.mul_assoc, Z.div_mul by lia. lia.
Qed.

(** a 32-bit unsigned field read back by `lwu` *)
Lemma zx32_fitD : forall w, 0 <= w < 2 ^ 32 -> zx32 (Z_to_bv 64 w) = Z_to_bv 64 w.
Proof. intros w Hw. unfold zx32. rewrite (unsigned_lit w) by lia. rewrite (Z.mod_small w) by lia. reflexivity. Qed.

Section Calls.
Context {rc : runConstT}.
Hypothesis MCR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeR6a.asan_memcpy_run6aR.

(** __asan_memcpy(D, Sr, n) at a call site, in the walk's memory terms (a copy of       's                      , which
    does not build at 1.4 yet; A_dkitF.amsR is its memset twin) *)
Lemma amcRD : forall RNG (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra spw gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (spc D Sr n : Z) (src junk : list byte),
  spw = Z_to_bv 64 spc -> 0 <= spc < 2 ^ 64 ->
  0 <= D -> D + n < 2 ^ 64 -> 0 <= Sr -> Sr + n < 2 ^ 64 -> 0 <= n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m Sr src -> length src = Z.to_nat n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m D [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat n) junk] ->
  (D + n <= Sr \/ Sr + n <= D) ->
  (0 < n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m Sr n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m D n /\ asan_win m Sr n /\ asan_win m D n) ->
  rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= spc - AM_STK -> spc <= 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m spc AM_STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (spc - AM_STK) AM_STK ->
  (D + n <= spc - AM_STK \/ spc <= D) -> (Sr + n <= spc - AM_STK \/ spc <= Sr) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (spc - AM_STK) AM_STK -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG Sr n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG D n ->
  (0 < n -> win_shad_rng RNG Sr n /\ win_shad_rng RNG D n) ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' D [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat n) src] ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(D, D + n); (spc - AM_STK, spc);
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (spc - AM_STK), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (spc - AM_STK) + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (spc - AM_STK) AM_STK))] m m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' spc AM_STK -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra spw gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra spw gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 Sr) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.A6A_ASAN_MEMCPY) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros until junk. intros ESP SPR D0 DH S0 SH N0 SRC LEN DST SEP SHZ RT MI SPL SPH SZ0 MAP SEPD SEPS RIMG RSTK RS RD RWIN K.
  assert (BSP : bv_unsigned spw = spc) by (subst spw; apply unsigned_lit; lia).
  assert (RDN : rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw Sr) (Z.to_nat n) = Some src).
  { change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
    pose proof (bytes_at_rdn psegs m Sr src 0 (length src) SRC ltac:(lia)) as R.
    rewrite Z.add_0_r, skipn_O, firstn_all in R. rewrite LEN in R. exact R. }
  eapply evtF_cut.
  { change (seg_rom psegs) with (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs).
    change psegs with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs at 1.
    eapply (MCR RNG ra spw gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 Sr) (Z_to_bv 64 n) a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m D Sr (Z.to_nat n) src junk);
      rewrite ?BSP, ?Z2Nat.id by lia;
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *;
      first [ exact RDN | exact DST | exact RT | exact MI | exact SZ0 | exact MAP | exact RIMG | exact RSTK | exact RS
            | exact RD | exact RWIN | exact SHZ | reflexivity | lia ]. }
  intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & DC & AG & SZ & GR & MI').
  subst ms'. rewrite BSP in AG, SZ. rewrite LEN, Z2Nat.id in AG by lia.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *.
  change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
  rewrite LEN in DC.
  eapply K; [exact DC | exact (A_dkitF.agree_munch3 _ _ _ _ _ _ AG) | exact (wmono_grow psegs m m' GR) | exact SZ | exact MI'].
Qed.

End Calls.
