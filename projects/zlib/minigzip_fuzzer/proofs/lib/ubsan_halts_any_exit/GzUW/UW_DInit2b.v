
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzUW.UW_DInit2b — deflateInit2_ between its allocations on gzio_fuzzer's UBSan image (U-B2 row 12;
    t1-uncompress)

    The plain lineage's GzW/DInit2b on the U kit.  Each lemma runs from a return of zcalloc to the next call (or
    the return), as continuations; the calls themselves (zcalloc -> malloc) are composed by the caller.
    - [dinit2_stateU] (0x1ec28): the state's allocation (1 x 5952 bytes) is NULL (Z_MEM_ERROR, nothing allocated)
      or a fresh 8-aligned block P (UBSan checks the alignment, trap 0x1edfc).  For P: strm->state = P and the
      state's header fields (the model's [s_setup (orc junk) b cs 2 15 8]), up to the window's allocation,
      zcalloc(opaque, 32768, 2) at 0x1ecc0.
    - [dinit2_winU] (0x1ecc4), [dinit2_prevU] (0x1ece0): state->window / state->prev = the result, up to the next
      zcalloc(opaque, 32768, 2).
    - [dinit2_headU] (0x1ecfc): state->head = the result, lit_bufsize = 16384 and high_water = 0, up to the pending
      buffer's allocation, zcalloc(opaque, 16384, 4).
    - [dinit2_last_failU] (0x1ed20): one of the four results is NULL: status FINISH_STATE, msg = "insufficient
      memory" (UBSan checks z_errmsg + 6), up to deflateEnd(strm) at 0x1edcc; [dinit2_end_retU]: Z_MEM_ERROR.
    The state block is read through U/Z_dinit_kit's recast: its first 212 bytes ([dinit_A]) and its last 71
    ([dinit_D0] / [dinit_D1]) as cells. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr Cells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import F_memset.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_ukit Z_dinit_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg ZIface DeflateState DeflateLz Deflate RefDeflateInitLib
  FillWinModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_DInit2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** 1.4: the state block's bytes after deflateInit2_'s memset, as the model sees them: the model keeps the block's
    first 8 bytes (they are overwritten by the strm pointer store before anything reads them) *)
Definition jkz (jks : list byte) : list byte := sub jks (Z.to_nat 0) (Z.to_nat 8) ++ repeat (Z_to_bv 8 0) (Z.to_nat 5960).
Definition jz0 : list byte := repeat (Z_to_bv 8 0) (Z.to_nat 5968).

Lemma jkz_zero : forall jks, length jks = Z.to_nat 5968 ->
  forall k, 8 <= Z.of_nat k -> nth k (jkz jks) (Z_to_bv 8 0) = Z_to_bv 8 0.
Proof.
  intros jks LJ k Hk. unfold jkz. rewrite app_nth2.
  - apply nth_repeat.
  - rewrite sub_length; [lia| lia].
Qed.

Lemma jkz_length : forall jks, length jks = Z.to_nat 5968 -> length (jkz jks) = Z.to_nat 5968.
Proof. intros jks LJ. unfold jkz. rewrite length_app, repeat_length, sub_length; lia. Qed.

Lemma jz0_zero : forall k, nth k jz0 (Z_to_bv 8 0) = Z_to_bv 8 0.
Proof. intros k. unfold jz0. apply nth_repeat. Qed.

Lemma orc_zero : forall j, (forall k, 8 <= Z.of_nat k -> nth k j (Z_to_bv 8 0) = Z_to_bv 8 0) ->
  forall i, 8 <= i -> orc j i = 0.
Proof.
  intros j H i Hi. unfold orc.
  match goal with |- context [nth ?k j ?d] => assert (E : nth k j d = Z_to_bv 8 0) by (apply H; lia); rewrite E end.
  reflexivity.
Qed.

Lemma agree_of_eq : forall lo hi (m m' : mem), (forall a, lo <= a < hi -> m' (wa a) = m (wa a)) -> agree_on lo hi m m'.
Proof.
  intros lo hi m m' H a Ha. split; [apply H; exact Ha|]. intros HW. unfold wview in *. rewrite (H a Ha). exact HW.
Qed.

(** the block after the memset, rewritten in its first 8 bytes (a proof device: a memory that agrees past byte 8) *)
Lemma fab8 : forall (mz0 : mem) (P : Z) (j8 : list byte), length j8 = 8%nat ->
  rw_cells usegs mz0 P [CB (Z.to_nat 5968) (repeat (Z_to_bv 8 0) (Z.to_nat 5968))] ->
  exists mz, rw_cells usegs mz P [CB (Z.to_nat 5968) (j8 ++ repeat (Z_to_bv 8 0) (Z.to_nat 5960))]
    /\ munch [(P, P + 8)] mz0 mz /\ wmono usegs mz0 mz.
Proof.
  intros mz0 P j8 L R.
  pose proof R as R'. destruct R' as [[_ (HP & HPN & _)] _]. cbn [cells_bytes cbytes app] in HPN.
  rewrite app_nil_r, repeat_length in HPN. change (Z.of_nat (Z.to_nat 5968)) with 5968 in HPN.
  assert (E5968 : Z.to_nat 5968 = (8 + Z.to_nat 5960)%nat) by (vm_compute; reflexivity).
  assert (R1 : rw_cells usegs mz0 P [CB 8 (repeat (Z_to_bv 8 0) 8); CB (Z.to_nat 5960) (repeat (Z_to_bv 8 0) (Z.to_nat 5960))]).
  { eapply rw_cells_recast; [exact R| | |].
    - cbn [cells_wf cell_wf]. rewrite !repeat_length. repeat split; reflexivity.
    - cbn [cells_bytes cbytes app]. rewrite app_nil_r, E5968, repeat_app. reflexivity.
    - cbn [cells_size csize]. lia. }
  pose proof (rw_cells_write usegs mz0 P _ 0%nat (CB 8 (repeat (Z_to_bv 8 0) 8)) (CB 8 j8) R1 eq_refl eq_refl L) as RW.
  cbn [cell_upd] in RW.
  eexists. split; [|split].
  - eapply rw_cells_recast; [eapply RW| | |].
    + cbn [cells_wf cell_wf]. repeat split. rewrite length_app, repeat_length. lia.
    + cbn [cells_bytes cbytes app]. rewrite ?app_nil_r. reflexivity.
    + cbn [cells_size csize cell_upd Nat.eqb]. lia.
  - eapply munch_write; [apply munch_refl| lia| cbn [length cbytes]; rewrite L; lia| ].
    cbn [length cbytes]. cbn [inside]. rewrite L. lia.
  - apply wmono_write. apply wmono_refl.
Qed.

(** the state's first 212 bytes once its header fields are set, with the window/prev/head pointer words *)
Definition dinit_A (S : Z) (jks : list byte) (b : blk) (cs : cstrm) (pW pP pH : word) : list cell :=
  dsA_raw (wz S) (jw jks 16) (jw jks 32) (wz 0) pW pP pH (s_setup (orc jks) b cs 2 15 8)
          (jp jks 12 4) (jp jks 52 4) (jp jks 73 3) (jp jks 92 4) (jp jks 148 4).

(** the state's last 71 bytes: as malloc left them, then with lit_bufsize = 16384 and high_water = 0 *)
Definition dinit_D0 (jks : list byte) (b : blk) (cs : cstrm) : list cell :=
  dsD_raw (jw jks 5888) (ds_of_oracle (orc jks) b cs) (jp jks 5881 7) (jp jks 5908 4) (jp jks 5938 2) (jp jks 5944 4) (jp jks 5960 4).
Definition dinit_D1 (jks : list byte) (b : blk) (cs : cstrm) : list cell :=
  dsD_raw (jw jks 5888) (s_lbs (s_setup (orc jks) b cs 2 15 8) 8) (jp jks 5881 7) (jp jks 5908 4) (jp jks 5938 2) (jp jks 5944 4) (jp jks 5960 4).

Ltac ext_side := first [lia | (rewrite ?Z2Nat.id by lia; lia) | (cbn; lia)].
Ltac ext_cells Hext SUBEQ :=
  cbn [s_lbs s_setup set_status set_wrap set_gzhead set_w_bits set_w_size set_w_mask set_hash_bits set_hash_size set_hash_mask
       set_hash_shift set_high_water set_lit_bufsize
       ds_of_oracle ds_status ds_pending_buf_size ds_pending ds_wrap ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask
       ds_window_size ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match
       ds_match_available ds_strstart ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level
       ds_strategy ds_good_match ds_nice_match ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len ds_matches ds_insert
       ds_bi_buf ds_bi_valid ds_high_water];
  unfold jw, jp, init_u64, init_u32, init_u16, init_u8;
  repeat rewrite Hext by ext_side;
  repeat rewrite SUBEQ by ext_side;
  reflexivity.

Lemma dinit_A_ext : forall S jA jB b cs,
  (forall i, 8 <= i -> orc jA i = orc jB i) ->
  (forall off n : nat, 8 <= Z.of_nat off -> Z.of_nat off + Z.of_nat n <= 5968 -> sub jA off n = sub jB off n) ->
  dinit_A S jA b cs (jw jA 96) (jw jA 112) (jw jA 120) = dinit_A S jB b cs (jw jB 96) (jw jB 112) (jw jB 120).
Proof. intros S jA jB b cs Hext SUBEQ. unfold dinit_A, dsA_raw. ext_cells Hext SUBEQ. Qed.

Lemma dinit_D0_ext : forall jA jB b cs,
  (forall i, 8 <= i -> orc jA i = orc jB i) ->
  (forall off n : nat, 8 <= Z.of_nat off -> Z.of_nat off + Z.of_nat n <= 5968 -> sub jA off n = sub jB off n) ->
  dinit_D0 jA b cs = dinit_D0 jB b cs.
Proof. intros jA jB b cs Hext SUBEQ. unfold dinit_D0, dsD_raw. ext_cells Hext SUBEQ. Qed.

Lemma dinit_D1_ext : forall jA jB b cs,
  (forall i, 8 <= i -> orc jA i = orc jB i) ->
  (forall off n : nat, 8 <= Z.of_nat off -> Z.of_nat off + Z.of_nat n <= 5968 -> sub jA off n = sub jB off n) ->
  dinit_D1 jA b cs = dinit_D1 jB b cs.
Proof. intros jA jB b cs Hext SUBEQ. unfold dinit_D1, dsD_raw. ext_cells Hext SUBEQ. Qed.

(** the state's first 212 bytes on the Z_MEM_ERROR path: pending_buf (a pointer word) and its size 65536 stored,
    status FINISH_STATE (666) *)
Definition dsA_rawx (pS pPB pPO pGZ pW pP pH : word) (st pbs : Z) (s : deflate_state) (h1 h2 h3 h4 h5 : list byte)
    : list cell :=
  [C8 pS; C4 (wz st); CB 4 h1; C8 pPB; C8 (wz pbs); C8 pPO; C8 (wz (ds_pending s)); C4 (wz (ds_wrap s)); CB 4 h2;
   C8 pGZ; C8 (wz (ds_gzindex s)); C1 (Z_to_bv 8 (ds_method s)); CB 3 h3; C4 (wz (ds_last_flush s));
   C4 (wz (ds_w_size s)); C4 (wz (ds_w_bits s)); C4 (wz (ds_w_mask s)); CB 4 h4; C8 pW; C8 (wz (ds_window_size s));
   C8 pP; C8 pH; C4 (wz (ds_ins_h s)); C4 (wz (ds_hash_size s)); C4 (wz (ds_hash_bits s)); C4 (wz (ds_hash_mask s));
   C4 (wz (ds_hash_shift s)); CB 4 h5; C8 (wz (ds_block_start s)); C4 (wz (ds_match_length s));
   C4 (wz (ds_prev_match s)); C4 (wz (ds_match_available s)); C4 (wz (ds_strstart s)); C4 (wz (ds_match_start s));
   C4 (wz (ds_lookahead s)); C4 (wz (ds_prev_length s)); C4 (wz (ds_max_chain_length s));
   C4 (wz (ds_max_lazy_match s)); C4 (wz (ds_level s)); C4 (wz (ds_strategy s)); C4 (wz (ds_good_match s));
   C4 (wz (ds_nice_match s))].

Definition dinit_Af (S : Z) (jks : list byte) (b : blk) (cs : cstrm) (pB pW pP pH : word) : list cell :=
  dsA_rawx (wz S) pB (jw jks 32) (wz 0) pW pP pH 666 65536 (s_setup (orc jks) b cs 2 15 8)
           (jp jks 12 4) (jp jks 52 4) (jp jks 73 3) (jp jks 92 4) (jp jks 148 4).

(** strm->msg = ERR_MSG(Z_MEM_ERROR) ("insufficient memory", z_errmsg[6]) *)
Definition dinit_privf (P : Z) : list cell :=
  [C8 (wz (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x39e)%Z)); C8 (wz P); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)].

Lemma dinit_privf_msg : msg_ptr 6 = (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x39e)%Z).
Proof. reflexivity. Qed.

(** the stream's private cells once strm->state = P *)
Definition dinit_priv2 (P : Z) : list cell := [C8 (wz 0); C8 (wz P); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)].

Lemma dinit2_stateU : forall (Q : machine_state -> Prop) (S lv sg lo P : Z) (jstate : word) (jks junkF : list byte)
    (b : blk) (cs : cstrm)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a1 a2 a3 a4 a5 a6 a7 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  0 <= lv <= 9 -> 0 <= sg <= 4 ->
  (S + 112 <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= S) -> 0 < S -> S + 112 < 2 ^ 63 -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo -> lo <= bv_unsigned sp + -80 ->
  bv_unsigned sp < 2 ^ 63 ->
  (S + 112 <= lo \/ bv_unsigned sp <= S) ->
  stk usegs m lo (bv_unsigned sp + -80) ->
  rw_cells usegs m (bv_unsigned sp + -80) [CB 8 junkF; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  rw_cells usegs m (S + 48) (dinit_priv jstate) -> mem_inv usegs m ->
  (a0 = wz 0 \/ (a0 = wz P /\ 0 < P /\ P mod 8 = 0 /\ (P + 5968 <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= P) /\ P + 5968 <= lo
                 /\ (P + 5968 <= S \/ S + 112 <= P) /\ rw_cells usegs m P [CB (Z.to_nat 5968) jks])) ->
  (a0 = wz 0 ->
   forall (t0' t1' a1' a2' a3' a4' a5' a6' a7' : word),
     evt usegs Q (MS (mkR ra sp gp tp t0' t1' t2 s0 s1 (wz (-4)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9
                          s10 s11 t3 t4 t5 t6)
                     F (ret_pc ra) fc None m (seg_rom usegs))) ->
  (a0 = wz P ->
   forall (mz : mem), rw_cells usegs mz P [CB (Z.to_nat 5968) (jkz jks)] ->
   forall (t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
     agree_on (P + 212) (P + 5881) mz m' ->
     munch [(S + 48, S + 88); (P, P + 5968)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
     stk usegs m' lo (bv_unsigned sp + -80) ->
     rw_cells usegs m' (bv_unsigned sp + -80) [CB 8 junkF; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     rw_cells usegs m' (S + 48) (dinit_priv2 P) ->
     rw_cells usegs m' P (dinit_A S (jkz jks) b cs (jw (jkz jks) 96) (jw (jkz jks) 112) (jw (jkz jks) 120)) ->
     rw_cells usegs m' (P + 5881) (dinit_D0 (jkz jks) b cs) ->
     evt usegs Q (MS (mkR (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x20c)%Z)) (wz (bv_unsigned sp + -80)) gp tp t0' t1' t2' (wz S) (wz P) (wz 0) (wz 32768)
                          (wz 2) a3' a4' a5' a6' a7' (wz (P + 5888)) (wz (sg mod 2 ^ 64)) (wz lv) (wz 2) (wz 8)
                          (wz 15) s8 s9 s10 s11 t3' t4' t5' t6')
                     F (wz Z_ZCALLOC) fc None m' (seg_rom usegs))) ->
  evt usegs Q (MS (mkR (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x16c)%Z)) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz S) s1 a0 a1 a2 a3 a4 a5 a6 a7
                       (wz 5968) (wz (sg mod 2 ^ 64)) (wz lv) (wz 2) (wz 8) (wz 15) s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x16c)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros HLV HSG SIMG HS0 HS63 LOIMG LOSP SP63 SEP STK FR ZS MI HA0 KNULL KP. unfold dinit_priv in ZS.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  destruct HA0 as [-> | (-> & P0 & P8 & PIMG & PLO & PSEP & CBs)].
  - (* NULL: Z_MEM_ERROR *)
    zs. zs. zs. if_true.
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
    release_frame FR STK (bv_unsigned sp).
    eapply (KNULL eq_refl).
  - assert (EUP : bv_unsigned (wz P) = P) by (apply unsigned_lit; lia).
    pose proof (recast_len m P jks CBs) as LJ.
    pose proof (munch_refl [(S + 48, S + 88); (P, P + 5968)] m) as MU. pose proof (wmono_refl usegs m) as WM.
    zs. zs. zs. if_false.
    (* mv a0,s1; li a1,0; mv a2,s2; jal memset *)
    zs. zs. zs. zs.
    lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
      eapply evt_cut; [eapply memset_callZ with (D := P) (C := 0) (N := 5968); [exact CBs| eassumption| lia| lia| lia| lia]
                      | post_call segs mm] end.
    lazymatch type of POST with rw_cells _ ?mm _ _ => rename mm into mz end.
    change (0 mod 256) with 0 in POST.
    assert (CB0 : rw_cells usegs mz P [CB (Z.to_nat 5968) jz0]) by (unfold jz0; exact POST).
    pose proof (jkz_length jks LJ) as LJz.
    assert (J8 : length (sub jks (Z.to_nat 0) (Z.to_nat 8)) = 8%nat) by (rewrite sub_length; lia).
    pose proof (fab8 mz P _ J8 POST) as FB. clear POST.
    destruct FB as (mzf & CBz & MUf & WMf).
    change (sub jks (Z.to_nat 0) (Z.to_nat 8) ++ repeat (Z_to_bv 8 0) (Z.to_nat 5960)) with (jkz jks) in CBz.
    assert (HZ0 : forall k, 8 <= Z.of_nat k < 5968 -> nth k jz0 (Z_to_bv 8 0) = Z_to_bv 8 0) by (intros k Hk; apply jz0_zero).
    assert (HZm : forall k, 8 <= Z.of_nat k < 5968 -> nth k (jkz jks) (Z_to_bv 8 0) = Z_to_bv 8 0)
      by (intros k Hk; apply (jkz_zero jks LJ); lia).
    assert (HEXT : forall i, 8 <= i -> orc jz0 i = orc (jkz jks) i).
    { intros i Hi. rewrite (orc_zero jz0 (fun k _ => jz0_zero k) i Hi). symmetry. apply orc_zero; [apply (jkz_zero jks LJ)| exact Hi]. }
    assert (SUBEQ : forall off n : nat, 8 <= Z.of_nat off -> Z.of_nat off + Z.of_nat n <= 5968 -> sub jz0 off n = sub (jkz jks) off n).
    { intros off n H8 Hn. rewrite (sub_zero mz P jz0 CB0 HZ0 n off H8 Hn), (sub_zero mzf P (jkz jks) CBz HZm n off H8 Hn). reflexivity. }
    pose proof (recast_A mz P jz0 b cs CB0) as GA. unfold dsA_raw in GA.
    pose proof (recast_D mz P jz0 b cs CB0 HZ0) as GD. unfold dsD_raw in GD.
    specialize (KP eq_refl mzf CBz).
    assert (EGZ : jw jz0 56 = wz 0) by (apply jw_zero; [lia| intros k Hk; apply HZ0; lia]).
    rewrite EGZ in GA.
    pose proof (munch_refl [(S + 48, S + 88); (P, P + 212)] mz) as MUz. pose proof (wmono_refl usegs mz) as WMz.
    zs. zs.
    uwalk (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x194)%Z) Z_DINIT2_TRAP.
    do 30 zs.
    replace (ret_pc (wz Z_ZCALLOC)) with (wz Z_ZCALLOC) by (symmetry; apply ret_pc_even; [unfold Z_ZCALLOC; lia| reflexivity]).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (AGz0 : agree_on (P + 212) (P + 5881) mz mm)
        by (replace (P + 5881) with (P + 212 + 5669) by lia;
            apply (agree_on_of_munch _ mz mm _ _ MUz WMz); [lia| lia| cbn [disjoint_from]; slia]);
      assert (AGf : agree_on (P + 212) (P + 5881) mzf mz)
        by (apply agree_of_eq; intros a Ha; symmetry; apply MUf; unfold wa; rewrite unsigned_lit by lia; cbn [outside]; lia);
      assert (AGz : agree_on (P + 212) (P + 5881) mzf mm) by (eapply agree_on_trans; [exact AGf| exact AGz0]);
      assert (GA' : rw_cells usegs mm P (dinit_A S (jkz jks) b cs (jw (jkz jks) 96) (jw (jkz jks) 112) (jw (jkz jks) 120)))
        by (rewrite <- (dinit_A_ext S jz0 (jkz jks) b cs HEXT SUBEQ); exact GA);
      assert (GD' : rw_cells usegs mm (P + 5881) (dinit_D0 (jkz jks) b cs))
        by (rewrite <- (dinit_D0_ext jz0 (jkz jks) b cs HEXT SUBEQ); exact GD);
      eapply KP; [exact AGz| exact MU| exact WM| assumption| exact STK| exact FR| exact ZS| exact GA'| exact GD'] end.
Qed.

(** the facts every return point between the allocations carries *)
Section MID.
Variables (Q : machine_state -> Prop) (S lv sg lo P : Z) (jks junkF : list byte) (b : blk) (cs : cstrm)
  (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
Hypothesis HLV : 0 <= lv <= 9.
Hypothesis HSG : 0 <= sg <= 4.
Hypothesis SIMG : S + 112 <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= S.
Hypothesis S0 : 0 < S.
Hypothesis HS63 : S + 112 < 2 ^ 63.
Hypothesis LOIMG : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
Hypothesis LOSP : lo <= bv_unsigned sp + -80.
Hypothesis SP63 : bv_unsigned sp < 2 ^ 63.
Hypothesis SEP : S + 112 <= lo \/ bv_unsigned sp <= S.
Hypothesis PIMG : P + 5968 <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= P.
Hypothesis P0 : 0 < P.
Hypothesis PLO : P + 5968 <= lo.
Hypothesis PSEP : P + 5968 <= S \/ S + 112 <= P.

Local Notation FRC := [CB 8 junkF; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Local Notation regs0 rret a0 a1 a2 a3 a4 a5 a6 a7 :=
  (mkR rret (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz S) (wz P) a0 a1 a2 a3 a4 a5 a6 a7
       (wz (P + 5888)) (wz (sg mod 2 ^ 64)) (wz lv) (wz 2) (wz 8) (wz 15) s8 s9 s10 s11 t3 t4 t5 t6).

Lemma dinit2_winU : forall (a0 a1 a2 a3 a4 a5 a6 a7 : word) (m : mem),
  stk usegs m lo (bv_unsigned sp + -80) -> rw_cells usegs m (bv_unsigned sp + -80) FRC ->
  rw_cells usegs m (S + 48) (dinit_priv2 P) ->
  rw_cells usegs m P (dinit_A S jks b cs (jw jks 96) (jw jks 112) (jw jks 120)) ->
  rw_cells usegs m (P + 5881) (dinit_D0 jks b cs) -> mem_inv usegs m ->
  (forall (a3' a4' : word) (m' : mem),
     munch [(P, P + 212)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
     stk usegs m' lo (bv_unsigned sp + -80) -> rw_cells usegs m' (bv_unsigned sp + -80) FRC ->
     rw_cells usegs m' (S + 48) (dinit_priv2 P) ->
     rw_cells usegs m' P (dinit_A S jks b cs a0 (jw jks 112) (jw jks 120)) ->
     rw_cells usegs m' (P + 5881) (dinit_D0 jks b cs) ->
     evt usegs Q (MS (regs0 (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x228)%Z)) (wz 0) (wz 32768) (wz 2) a3' a4' a5 a6 a7) F (wz Z_ZCALLOC) fc None m'
                     (seg_rom usegs))) ->
  evt usegs Q (MS (regs0 (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x20c)%Z)) a0 a1 a2 a3 a4 a5 a6 a7) F (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x20c)%Z)) fc None m (seg_rom usegs)).
Proof using PSEP PLO P0 PIMG SEP SP63 LOSP LOIMG HS63 S0 SIMG.
  intros until m. intros STK FR ZS GA GD MI K.
  unfold dinit_priv2 in ZS. unfold dinit_A, dsA_raw in GA. unfold dinit_D0, dsD_raw in GD.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz P) = P) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(P, P + 212)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  do 7 zs.
  replace (ret_pc (wz Z_ZCALLOC)) with (wz Z_ZCALLOC) by (symmetry; apply ret_pc_even; [unfold Z_ZCALLOC; lia| reflexivity]).
  eapply K; [exact MU| exact WM| assumption| exact STK| exact FR| exact ZS| exact GA| exact GD].
Qed.

Lemma dinit2_prevU : forall (pW a0 a1 a2 a3 a4 a5 a6 a7 : word) (m : mem),
  stk usegs m lo (bv_unsigned sp + -80) -> rw_cells usegs m (bv_unsigned sp + -80) FRC ->
  rw_cells usegs m (S + 48) (dinit_priv2 P) ->
  rw_cells usegs m P (dinit_A S jks b cs pW (jw jks 112) (jw jks 120)) ->
  rw_cells usegs m (P + 5881) (dinit_D0 jks b cs) -> mem_inv usegs m ->
  (forall (a3' a4' : word) (m' : mem),
     munch [(P, P + 212)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
     stk usegs m' lo (bv_unsigned sp + -80) -> rw_cells usegs m' (bv_unsigned sp + -80) FRC ->
     rw_cells usegs m' (S + 48) (dinit_priv2 P) ->
     rw_cells usegs m' P (dinit_A S jks b cs pW a0 (jw jks 120)) ->
     rw_cells usegs m' (P + 5881) (dinit_D0 jks b cs) ->
     evt usegs Q (MS (regs0 (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x244)%Z)) (wz 0) (wz 32768) (wz 2) a3' a4' a5 a6 a7) F (wz Z_ZCALLOC) fc None m'
                     (seg_rom usegs))) ->
  evt usegs Q (MS (regs0 (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x228)%Z)) a0 a1 a2 a3 a4 a5 a6 a7) F (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x228)%Z)) fc None m (seg_rom usegs)).
Proof using PSEP PLO P0 PIMG SEP SP63 LOSP LOIMG HS63 S0 SIMG.
  intros until m. intros STK FR ZS GA GD MI K.
  unfold dinit_priv2 in ZS. unfold dinit_A, dsA_raw in GA. unfold dinit_D0, dsD_raw in GD.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz P) = P) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(P, P + 212)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  do 7 zs.
  replace (ret_pc (wz Z_ZCALLOC)) with (wz Z_ZCALLOC) by (symmetry; apply ret_pc_even; [unfold Z_ZCALLOC; lia| reflexivity]).
  eapply K; [exact MU| exact WM| assumption| exact STK| exact FR| exact ZS| exact GA| exact GD].
Qed.

Lemma dinit2_headU : forall (pW pP a0 a1 a2 a3 a4 a5 a6 a7 : word) (m : mem),
  stk usegs m lo (bv_unsigned sp + -80) -> rw_cells usegs m (bv_unsigned sp + -80) FRC ->
  rw_cells usegs m (S + 48) (dinit_priv2 P) ->
  rw_cells usegs m P (dinit_A S jks b cs pW pP (jw jks 120)) ->
  rw_cells usegs m (P + 5881) (dinit_D0 jks b cs) -> mem_inv usegs m ->
  (forall (a3' : word) (m' : mem),
     munch [(P, P + 212); (P + 5881, P + 5968)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
     stk usegs m' lo (bv_unsigned sp + -80) -> rw_cells usegs m' (bv_unsigned sp + -80) FRC ->
     rw_cells usegs m' (S + 48) (dinit_priv2 P) ->
     rw_cells usegs m' P (dinit_A S jks b cs pW pP a0) ->
     rw_cells usegs m' (P + 5881) (dinit_D1 jks b cs) ->
     evt usegs Q (MS (regs0 (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x268)%Z)) (wz 0) (wz 16384) (wz 4) a3' a4 a5 a6 a7) F (wz Z_ZCALLOC) fc None m'
                     (seg_rom usegs))) ->
  evt usegs Q (MS (regs0 (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x244)%Z)) a0 a1 a2 a3 a4 a5 a6 a7) F (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x244)%Z)) fc None m (seg_rom usegs)).
Proof using PSEP PLO P0 PIMG SEP SP63 LOSP LOIMG HS63 S0 SIMG.
  intros until m. intros STK FR ZS GA GD MI K.
  unfold dinit_priv2 in ZS. unfold dinit_A, dsA_raw in GA. unfold dinit_D0, dsD_raw in GD.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz P) = P) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(P, P + 212); (P + 5881, P + 5968)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  do 9 zs.
  replace (ret_pc (wz Z_ZCALLOC)) with (wz Z_ZCALLOC) by (symmetry; apply ret_pc_even; [unfold Z_ZCALLOC; lia| reflexivity]).
  eapply K; [exact MU| exact WM| assumption| exact STK| exact FR| exact ZS| exact GA| exact GD].
Qed.

(** the pending buffer's result is in (0x1ed20) and one of the four allocations is NULL: status FINISH_STATE,
    msg = "insufficient memory" (UBSan's check of z_errmsg + 6, trap 0x1edfc), up to the call of deflateEnd(strm)
    at 0x1edcc *)
Lemma dinit2_last_failU : forall (pW pP pH a0 a1 a2 a3 a4 a5 a6 a7 : word) (m : mem),
  (pW = wz 0 \/ pP = wz 0 \/ pH = wz 0 \/ a0 = wz 0) ->
  stk usegs m lo (bv_unsigned sp + -80) -> rw_cells usegs m (bv_unsigned sp + -80) FRC ->
  rw_cells usegs m (S + 48) (dinit_priv2 P) ->
  rw_cells usegs m P (dinit_A S jks b cs pW pP pH) ->
  rw_cells usegs m (P + 5881) (dinit_D1 jks b cs) -> mem_inv usegs m -> relro_clean m ->
  (forall (a1' a2' a3' : word) (m' : mem),
     munch [(S + 48, S + 88); (P, P + 212)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
     stk usegs m' lo (bv_unsigned sp + -80) -> rw_cells usegs m' (bv_unsigned sp + -80) FRC ->
     rw_cells usegs m' (S + 48) (dinit_privf P) ->
     rw_cells usegs m' P (dinit_Af S jks b cs a0 pW pP pH) ->
     rw_cells usegs m' (P + 5881) (dinit_D1 jks b cs) ->
     evt usegs Q (MS (regs0 (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x31c)%Z)) (wz S) a1' a2' a3' a4 a5 a6 a7) F (wz (symaddr Symbols.Ubsan.s_deflateEnd)) fc None m' (seg_rom usegs))) ->
  evt usegs Q (MS (regs0 (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x268)%Z)) a0 a1 a2 a3 a4 a5 a6 a7) F (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x268)%Z)) fc None m (seg_rom usegs)).
Proof using PSEP PLO P0 PIMG SEP SP63 LOSP LOIMG HS63 S0 SIMG.
  intros until m. intros HNULL STK FR ZS GA GD MI RC K.
  unfold dinit_priv2 in ZS. unfold dinit_A, dsA_raw in GA. unfold dinit_D1, dsD_raw in GD.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz P) = P) by (apply unsigned_lit; lia).
  pose proof (got_zalloc_relro m RC) as GOT.
  pose proof (errmsg6_relro m RC) as EM6.
  pose proof (munch_refl [(S + 48, S + 88); (P, P + 212)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  do 5 zs.
  zs. if_cases K1; zify_cond K1.
  2: (zs; zs; if_cases K2; zify_cond K2).
  3: (zs; zs; if_cases K3; zify_cond K3).
  4: (zs; if_cases K4; zify_cond K4).
  5: (exfalso; destruct HNULL as [E|[E|[E|E]]]; subst; [apply K1| apply K2| apply K3| apply K4]; reflexivity).
  all: zs; zs; zs; zs; zs; ustep Z_DINIT2_TRAP; zs; zs; zs; zs.
  all: change (ds_lit_bufsize (s_lbs (s_setup (orc jks) b cs 2 15 8) 8)) with 16384 in GA.
  all: try replace (wz (bv_unsigned (zx32 (wz 16384)) ≪ 2)) with (wz 65536) in GA by (apply bv_eq; vm_compute; reflexivity).
  all: eapply K; [exact MU| exact WM| assumption| exact STK| exact FR| | | exact GD].
  all: [> exact ZS | unfold dinit_Af, dsA_rawx; exact GA
       | exact ZS | unfold dinit_Af, dsA_rawx; exact GA
       | exact ZS | unfold dinit_Af, dsA_rawx; exact GA
       | exact ZS | unfold dinit_Af, dsA_rawx; exact GA ].
Qed.

(** deflateEnd has returned (0x1edd0): Z_MEM_ERROR *)
Lemma dinit2_end_retU : forall (t0' t1' t2' a0 a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (m : mem),
  stk usegs m lo (bv_unsigned sp + -80) -> rw_cells usegs m (bv_unsigned sp + -80) FRC -> mem_inv usegs m ->
  (forall (a1' a2' a3' a4' a5' a6' a7' : word),
     evt usegs Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (-4)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7
                          s8 s9 s10 s11 t3' t4' t5' t6')
                     F (ret_pc ra) fc None m (seg_rom usegs))) ->
  evt usegs Q (MS (mkR (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x31c)%Z)) (wz (bv_unsigned sp + -80)) gp tp t0' t1' t2' (wz S) (wz P) a0 a1 a2 a3 a4 a5 a6 a7
                       (wz (P + 5888)) (wz (sg mod 2 ^ 64)) (wz lv) (wz 2) (wz 8) (wz 15) s8 s9 s10 s11 t3' t4' t5' t6')
                  F (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x31c)%Z)) fc None m (seg_rom usegs)).
Proof using LOSP.
  intros until m. intros STK FR MI K.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  do 12 zs.
  release_frame FR STK (bv_unsigned sp).
  apply K.
Qed.
End MID.
