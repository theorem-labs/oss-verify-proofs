(** * GzW.DInit2b: deflateInit2_ between its allocations on gzio_fuzzer's image
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
(* reloc_lits: moved to the unpatched link (inv3) *)

    Each lemma runs from a return of zcalloc to the next call (or the return), as continuations; the calls
    themselves (zcalloc -> malloc, [GzW.ZAlloc]) are composed by the caller of these lemmas.
    - [dinit2_state] (0x17c28): the state's allocation (1 x 5968 bytes) is NULL (Z_MEM_ERROR, nothing allocated)
      or a fresh block P.  For P: memset(P + 8, 0, 5960), then strm->state = P and the state's header fields
      (strm, status INIT_STATE, wrap 2, w_size/w_bits/w_mask, hash_size/hash_bits/hash_mask/hash_shift: the
      model's [s_setup (orc jkz) b cs 2 15 8] over the block's bytes after the memset, [jkz]), up to the window's
      allocation, zcalloc(opaque, 32768, 2) at 0x17ccc.
    - [dinit2_win] (0x17cd0): state->window = the result, up to the prev's allocation, zcalloc(opaque, 32768, 2).
    - [dinit2_prev] (0x17cec): state->prev = the result, up to the head's allocation, zcalloc(opaque, 32768, 2).
    - [dinit2_head] (0x17d08): state->head = the result, lit_bufsize = 16384 and high_water = 0, up to the
      pending buffer's allocation, zcalloc(opaque, 16384, 4).
    The window/prev/head results are not tested until all four are in.  The state block is read through
    [GzW.DInitKit]'s recast: its first 212 bytes ([dinit_A]) and its last 87 ([dinit_D0] / [dinit_D1]) as
    cells; the bytes between are not touched here.

    1.4 (       , 2026-11-07): the state is 5968 bytes and deflateInit2_ zeroes it past byte 8 (memset) right
    after the zalloc, so the recast runs on [jkz jks] (the block's first 8 bytes, then zeros) at the memory just
    after the memset, which [dinit2_state]'s continuation names ([mz]) with the block's cells there and the
    middle bytes' agreement since; gzhead is no longer stored (the memset left it 0); the frame's bottom slot
    keeps s8; each epilogue restores s8 (one more load); the memset clobbers the temporaries, so the success
    continuation takes them anew. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr Cells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_defl_kit F_memset.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg ZIface DeflateState DeflateLz Deflate RefDeflateInitLib FillWinModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInit2 DInitKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** 1.4: the state block's bytes after deflateInit2_'s memset(s + 8, 0, 5960) *)
Definition jkz (jks : list byte) : list byte := sub jks (Z.to_nat 0) (Z.to_nat 8) ++ repeat (Z_to_bv 8 0) (Z.to_nat 5960).

Lemma jkz_zero : forall jks, length jks = Z.to_nat 5968 ->
  forall k, 8 <= Z.of_nat k < 5968 -> nth k (jkz jks) (Z_to_bv 8 0) = Z_to_bv 8 0.
Proof.
  intros jks LJ k Hk. unfold jkz. rewrite app_nth2.
  - apply nth_repeat.
  - rewrite sub_length; [lia| lia].
Qed.

Lemma jkz_length : forall jks, length jks = Z.to_nat 5968 -> length (jkz jks) = Z.to_nat 5968.
Proof. intros jks LJ. unfold jkz. rewrite length_app, repeat_length, sub_length; lia. Qed.

(** the state's first 212 bytes once its header fields are set, with the window/prev/head pointer words *)
Definition dinit_A (S : Z) (jks : list byte) (b : blk) (cs : cstrm) (pW pP pH : word) : list cell :=
  dsA_raw (wz S) (jw jks 16) (jw jks 32) (wz 0) pW pP pH (s_setup (orc jks) b cs 2 15 8)
          (jp jks 12 4) (jp jks 52 4) (jp jks 73 3) (jp jks 92 4) (jp jks 148 4).

(** the state's last 87 bytes: as the memset left them, then with lit_bufsize = 16384 and high_water = 0 *)
Definition dinit_D0 (jks : list byte) (b : blk) (cs : cstrm) : list cell :=
  dsD_raw (jw jks 5888) (ds_of_oracle (orc jks) b cs) (jp jks 5881 7) (jp jks 5908 4) (jp jks 5938 2) (jp jks 5944 4) (jp jks 5960 4).
Definition dinit_D1 (jks : list byte) (b : blk) (cs : cstrm) : list cell :=
  dsD_raw (jw jks 5888) (s_lbs (s_setup (orc jks) b cs 2 15 8) 8) (jp jks 5881 7) (jp jks 5908 4) (jp jks 5938 2)
          (jp jks 5944 4) (jp jks 5960 4).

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
  [C8 (wz (symaddr (Symbols.Plain.Sec.s_rodata + 0x39e)%Z)); C8 (wz P); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)].

Lemma dinit_privf_msg : msg_ptr 6 = (symaddr (Symbols.Plain.Sec.s_rodata + 0x39e)%Z).
Proof. reflexivity. Qed.

(** the stream's private cells once strm->state = P *)
Definition dinit_priv2 (P : Z) : list cell := [C8 (wz 0); C8 (wz P); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)].

Lemma dinit2_state : forall (Q : machine_state -> Prop) (S lv sg lo P : Z) (jstate : word) (jks : list byte)
    (b : blk) (cs : cstrm)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a1 a2 a3 a4 a5 a6 a7 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  0 <= lv <= 9 -> 0 <= sg <= 4 ->
  (S + 112 <= 0x10000 \/ (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= S) -> 0 < S -> S + 112 < 2 ^ 63 -> (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo -> lo <= bv_unsigned sp + -80 -> bv_unsigned sp < 2 ^ 63 ->
  (S + 112 <= lo \/ bv_unsigned sp <= S) ->
  stk psegs m lo (bv_unsigned sp + -80) ->
  rw_cells psegs m (bv_unsigned sp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  rw_cells psegs m (S + 48) (dinit_priv jstate) -> mem_inv psegs m ->
  (a0 = wz 0 \/ (a0 = wz P /\ 0 < P /\ (P + 5968 <= 0x10000 \/ (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= P) /\ P + 5968 <= lo /\ (P + 5968 <= S \/ S + 112 <= P)
                 /\ rw_cells psegs m P [CB (Z.to_nat 5968) jks])) ->
  (a0 = wz 0 ->
   forall (t0' t1' a1' a2' a3' a4' a5' a6' a7' : word),
     evt psegs Q (MS (mkR ra sp gp tp t0' t1' t2 s0 s1 (wz (-4)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                     F (ret_pc ra) fc None m (seg_rom psegs))) ->
  (a0 = wz P ->
   forall (mz : mem), rw_cells psegs mz P [CB (Z.to_nat 5968) (jkz jks)] ->
   forall (t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
     agree_on (P + 212) (P + 5881) mz m' ->
     munch [(S + 48, S + 88); (P, P + 5968)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     stk psegs m' lo (bv_unsigned sp + -80) ->
     rw_cells psegs m' (bv_unsigned sp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     rw_cells psegs m' (S + 48) (dinit_priv2 P) ->
     rw_cells psegs m' P (dinit_A S (jkz jks) b cs (jw (jkz jks) 96) (jw (jkz jks) 112) (jw (jkz jks) 120)) ->
     rw_cells psegs m' (P + 5881) (dinit_D0 (jkz jks) b cs) ->
     evt psegs Q (MS (mkR (wz (symaddr (Symbols.Plain.s_deflateInit2_ + 0x200)%Z)) (wz (bv_unsigned sp + -80)) gp tp t0' t1' t2' (wz S) (wz P) (wz 0) (wz 32768) (wz 2)
                          a3' a4' a5' a6' a7' (wz (sg mod 2 ^ 64)) (wz lv) (wz (P + 5888)) (wz 2) (wz 15) (wz 8)
                          s8 s9 s10 s11 t3' t4' t5' t6')
                     F (wz Z_ZCALLOC) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR (wz (symaddr (Symbols.Plain.s_deflateInit2_ + 0x158)%Z)) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz S) s1 a0 a1 a2 a3 a4 a5 a6 a7
                       (wz (sg mod 2 ^ 64)) (wz lv) s4 (wz 2) (wz 15) (wz 8) s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz (symaddr (Symbols.Plain.s_deflateInit2_ + 0x158)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros HLV HSG SIMG HS0 HS63 LOIMG LOSP SP63 SEP STK FR ZS MI HA0 KNULL KP. unfold dinit_priv in ZS.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  destruct HA0 as [-> | (-> & P0 & PIMG & PLO & PSEP & CBs)].
  - (* NULL: Z_MEM_ERROR *)
    zs. zs. zs. if_true.
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. (* 1.4: + ld s8 *)
    release_frame FR STK (bv_unsigned sp).
    eapply (KNULL eq_refl).
  - assert (EUP : bv_unsigned (wz P) = P) by (apply unsigned_lit; lia).
    pose proof (recast_len m P jks CBs) as LJ.
    assert (CBs' : rw_cells psegs m P [CB (length jks) jks]) by (rewrite LJ; exact CBs).
    pose proof (cb_subZ m P jks 8 5960 CBs' ltac:(lia) ltac:(lia) ltac:(rewrite LJ; lia)) as C8r.
    pose proof (cb_subZ m P jks 0 8 CBs' ltac:(lia) ltac:(lia) ltac:(rewrite LJ; lia)) as C8l. rewrite Z.add_0_r in C8l.
    clear CBs CBs'.
    pose proof (munch_refl [(S + 48, S + 88); (P, P + 5968)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* mv s1,a0; li a0,-4; beqz s1 (not NULL); li a0,23; sll; li a1,8; add s4; bne s6,a1 (15 <> 8) *)
    zs. zs. zs. if_false.
    zs. zs. zs. zs. zs. if_true.
    (* add a0,s1,8; lui; addw a2 = 5960; li a1,0; jal memset *)
    zs. zs. zs. zs. zs.
    lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
      eapply evt_cut; [eapply memset_callZ with (D := P + 8) (C := 0) (N := 5960); [exact C8r| eassumption| lia| lia| lia| lia]
                      | post_call segs mm] end.
    lazymatch type of POST with rw_cells _ ?mm _ _ => rename mm into mz end.
    change (0 mod 256) with 0 in POST.
    assert (CBz : rw_cells psegs mz P [CB (Z.to_nat 5968) (jkz jks)]).
    { assert (J : rw_cells psegs mz P ([CB (Z.to_nat 8) (sub jks (Z.to_nat 0) (Z.to_nat 8))]
                                       ++ [CB (Z.to_nat 5960) (repeat (Z_to_bv 8 0) (Z.to_nat 5960))])).
      { apply rw_cells_app. split; [exact C8l|]. cbn [cells_size csize].
        replace (P + Z.of_nat (Z.to_nat 8 + 0)) with (P + 8) by lia. exact POST. }
      unfold jkz. eapply rw_cells_recast'; [exact J| |].
      - cbn [cells_wf cell_wf app]. split; [|exact I].
        rewrite length_app, repeat_length, sub_length; lia.
      - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity. }
    clear C8l POST.
    assert (LJz : length (jkz jks) = Z.to_nat 5968) by (apply jkz_length; exact LJ).
    pose proof (jkz_zero jks LJ) as HZz.
    pose proof (recast_A mz P (jkz jks) b cs CBz) as GA. unfold dsA_raw in GA.
    pose proof (recast_D mz P (jkz jks) b cs CBz HZz) as GD. unfold dsD_raw in GD.
    (* the block's cells at mz go to the continuation now: the stores below would drop them *)
    specialize (KP eq_refl mz CBz). clear CBz.
    (* gzhead is not stored at 1.4: the memset left it 0 *)
    assert (EGZ : jw (jkz jks) 56 = wz 0) by (apply jw_zero; [lia| intros k Hk; apply HZz; lia]).
    rewrite EGZ in GA.
    pose proof (munch_refl [(S + 48, S + 88); (P, P + 212)] mz) as MUz. pose proof (wmono_refl psegs mz) as WMz.
    (* sd s1,56(s0) ... sw a1,80(s1); li a2,2; jalr a3 (the window's zalloc) *)
    do 28 zs.
    replace (ret_pc (wz Z_ZCALLOC)) with (wz Z_ZCALLOC) by (symmetry; apply ret_pc_even; [unfold Z_ZCALLOC; lia| reflexivity]).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (AGz : agree_on (P + 212) (P + 5881) mz mm)
        by (replace (P + 5881) with (P + 212 + 5669) by lia;
            apply (agree_on_of_munch _ mz mm _ _ MUz WMz); [lia| lia| cbn [disjoint_from]; slia]) end.
    eapply KP; [exact AGz| exact MU| exact WM| assumption| exact STK| exact FR| exact ZS| exact GA| exact GD].
Qed.

(** the facts every return point between the allocations carries *)
Section MID.
Variables (Q : machine_state -> Prop) (S lv sg lo P : Z) (jks : list byte) (b : blk) (cs : cstrm)
  (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
Hypothesis HLV : 0 <= lv <= 9.
Hypothesis HSG : 0 <= sg <= 4.
Hypothesis SIMG : S + 112 <= 0x10000 \/ (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= S.
Hypothesis S0 : 0 < S.
Hypothesis HS63 : S + 112 < 2 ^ 63.
Hypothesis LOIMG : (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
Hypothesis LOSP : lo <= bv_unsigned sp + -80.
Hypothesis SP63 : bv_unsigned sp < 2 ^ 63.
Hypothesis SEP : S + 112 <= lo \/ bv_unsigned sp <= S.
Hypothesis PIMG : P + 5968 <= 0x10000 \/ (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= P.
Hypothesis P0 : 0 < P.
Hypothesis PLO : P + 5968 <= lo.
Hypothesis PSEP : P + 5968 <= S \/ S + 112 <= P.

Local Notation FRC := [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Local Notation regs0 rret a0 a1 a2 a3 a4 a5 a6 a7 :=
  (mkR rret (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz S) (wz P) a0 a1 a2 a3 a4 a5 a6 a7
       (wz (sg mod 2 ^ 64)) (wz lv) (wz (P + 5888)) (wz 2) (wz 15) (wz 8) s8 s9 s10 s11 t3 t4 t5 t6).

Lemma dinit2_win : forall (a0 a1 a2 a3 a4 a5 a6 a7 : word) (m : mem),
  stk psegs m lo (bv_unsigned sp + -80) -> rw_cells psegs m (bv_unsigned sp + -80) FRC ->
  rw_cells psegs m (S + 48) (dinit_priv2 P) ->
  rw_cells psegs m P (dinit_A S jks b cs (jw jks 96) (jw jks 112) (jw jks 120)) ->
  rw_cells psegs m (P + 5881) (dinit_D0 jks b cs) -> mem_inv psegs m ->
  (forall (a3' a4' : word) (m' : mem),
     munch [(P, P + 212)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     stk psegs m' lo (bv_unsigned sp + -80) -> rw_cells psegs m' (bv_unsigned sp + -80) FRC ->
     rw_cells psegs m' (S + 48) (dinit_priv2 P) ->
     rw_cells psegs m' P (dinit_A S jks b cs a0 (jw jks 112) (jw jks 120)) ->
     rw_cells psegs m' (P + 5881) (dinit_D0 jks b cs) ->
     evt psegs Q (MS (regs0 (wz (symaddr (Symbols.Plain.s_deflateInit2_ + 0x21c)%Z)) (wz 0) (wz 32768) (wz 2) a3' a4' a5 a6 a7) F (wz Z_ZCALLOC) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (regs0 (wz (symaddr (Symbols.Plain.s_deflateInit2_ + 0x200)%Z)) a0 a1 a2 a3 a4 a5 a6 a7) F (wz (symaddr (Symbols.Plain.s_deflateInit2_ + 0x200)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK FR ZS GA GD MI K.
  unfold dinit_priv2 in ZS. unfold dinit_A, dsA_raw in GA. unfold dinit_D0, dsD_raw in GD.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz P) = P) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(P, P + 212)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  do 7 zs.
  replace (ret_pc (wz Z_ZCALLOC)) with (wz Z_ZCALLOC) by (symmetry; apply ret_pc_even; [unfold Z_ZCALLOC; lia| reflexivity]).
  eapply K; [exact MU| exact WM| assumption| exact STK| exact FR| exact ZS| exact GA| exact GD].
Qed.

Lemma dinit2_prev : forall (pW a0 a1 a2 a3 a4 a5 a6 a7 : word) (m : mem),
  stk psegs m lo (bv_unsigned sp + -80) -> rw_cells psegs m (bv_unsigned sp + -80) FRC ->
  rw_cells psegs m (S + 48) (dinit_priv2 P) ->
  rw_cells psegs m P (dinit_A S jks b cs pW (jw jks 112) (jw jks 120)) ->
  rw_cells psegs m (P + 5881) (dinit_D0 jks b cs) -> mem_inv psegs m ->
  (forall (a3' a4' : word) (m' : mem),
     munch [(P, P + 212)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     stk psegs m' lo (bv_unsigned sp + -80) -> rw_cells psegs m' (bv_unsigned sp + -80) FRC ->
     rw_cells psegs m' (S + 48) (dinit_priv2 P) ->
     rw_cells psegs m' P (dinit_A S jks b cs pW a0 (jw jks 120)) ->
     rw_cells psegs m' (P + 5881) (dinit_D0 jks b cs) ->
     evt psegs Q (MS (regs0 (wz (symaddr (Symbols.Plain.s_deflateInit2_ + 0x238)%Z)) (wz 0) (wz 32768) (wz 2) a3' a4' a5 a6 a7) F (wz Z_ZCALLOC) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (regs0 (wz (symaddr (Symbols.Plain.s_deflateInit2_ + 0x21c)%Z)) a0 a1 a2 a3 a4 a5 a6 a7) F (wz (symaddr (Symbols.Plain.s_deflateInit2_ + 0x21c)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK FR ZS GA GD MI K.
  unfold dinit_priv2 in ZS. unfold dinit_A, dsA_raw in GA. unfold dinit_D0, dsD_raw in GD.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz P) = P) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(P, P + 212)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  do 7 zs.
  replace (ret_pc (wz Z_ZCALLOC)) with (wz Z_ZCALLOC) by (symmetry; apply ret_pc_even; [unfold Z_ZCALLOC; lia| reflexivity]).
  eapply K; [exact MU| exact WM| assumption| exact STK| exact FR| exact ZS| exact GA| exact GD].
Qed.

Lemma dinit2_head : forall (pW pP a0 a1 a2 a3 a4 a5 a6 a7 : word) (m : mem),
  stk psegs m lo (bv_unsigned sp + -80) -> rw_cells psegs m (bv_unsigned sp + -80) FRC ->
  rw_cells psegs m (S + 48) (dinit_priv2 P) ->
  rw_cells psegs m P (dinit_A S jks b cs pW pP (jw jks 120)) ->
  rw_cells psegs m (P + 5881) (dinit_D0 jks b cs) -> mem_inv psegs m ->
  (forall (a3' : word) (m' : mem),
     munch [(P, P + 212); (P + 5881, P + 5968)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     stk psegs m' lo (bv_unsigned sp + -80) -> rw_cells psegs m' (bv_unsigned sp + -80) FRC ->
     rw_cells psegs m' (S + 48) (dinit_priv2 P) ->
     rw_cells psegs m' P (dinit_A S jks b cs pW pP a0) ->
     rw_cells psegs m' (P + 5881) (dinit_D1 jks b cs) ->
     evt psegs Q (MS (regs0 (wz (symaddr (Symbols.Plain.s_deflateInit2_ + 0x25c)%Z)) (wz 0) (wz 16384) (wz 4) a3' a4 a5 a6 a7) F (wz Z_ZCALLOC) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (regs0 (wz (symaddr (Symbols.Plain.s_deflateInit2_ + 0x238)%Z)) a0 a1 a2 a3 a4 a5 a6 a7) F (wz (symaddr (Symbols.Plain.s_deflateInit2_ + 0x238)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK FR ZS GA GD MI K.
  unfold dinit_priv2 in ZS. unfold dinit_A, dsA_raw in GA. unfold dinit_D0, dsD_raw in GD.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz P) = P) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(P, P + 212); (P + 5881, P + 5968)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  do 9 zs.
  replace (ret_pc (wz Z_ZCALLOC)) with (wz Z_ZCALLOC) by (symmetry; apply ret_pc_even; [unfold Z_ZCALLOC; lia| reflexivity]).
  eapply K; [exact MU| exact WM| assumption| exact STK| exact FR| exact ZS| exact GA| exact GD].
Qed.

(** the pending buffer's result is in (0x17cc8) and one of the four allocations is NULL: status FINISH_STATE,
    msg = "insufficient memory", up to the call of deflateEnd(strm) at 0x17dd0 *)
Lemma dinit2_last_fail : forall (pW pP pH a0 a1 a2 a3 a4 a5 a6 a7 : word) (m : mem),
  (pW = wz 0 \/ pP = wz 0 \/ pH = wz 0 \/ a0 = wz 0) ->
  stk psegs m lo (bv_unsigned sp + -80) -> rw_cells psegs m (bv_unsigned sp + -80) FRC ->
  rw_cells psegs m (S + 48) (dinit_priv2 P) ->
  rw_cells psegs m P (dinit_A S jks b cs pW pP pH) ->
  rw_cells psegs m (P + 5881) (dinit_D1 jks b cs) -> mem_inv psegs m -> relro_clean m ->
  (forall (a1' a2' a3' : word) (m' : mem),
     munch [(S + 48, S + 88); (P, P + 212)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     stk psegs m' lo (bv_unsigned sp + -80) -> rw_cells psegs m' (bv_unsigned sp + -80) FRC ->
     rw_cells psegs m' (S + 48) (dinit_privf P) ->
     rw_cells psegs m' P (dinit_Af S jks b cs a0 pW pP pH) ->
     rw_cells psegs m' (P + 5881) (dinit_D1 jks b cs) ->
     evt psegs Q (MS (regs0 (wz (symaddr (Symbols.Plain.s_deflateInit2_ + 0x304)%Z)) (wz S) a1' a2' a3' a4 a5 a6 a7) F (wz (symaddr Symbols.Plain.s_deflateEnd)) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (regs0 (wz (symaddr (Symbols.Plain.s_deflateInit2_ + 0x25c)%Z)) a0 a1 a2 a3 a4 a5 a6 a7) F (wz (symaddr (Symbols.Plain.s_deflateInit2_ + 0x25c)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros HNULL STK FR ZS GA GD MI RC K.
  unfold dinit_priv2 in ZS. unfold dinit_A, dsA_raw in GA. unfold dinit_D1, dsD_raw in GD.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz P) = P) by (apply unsigned_lit; lia).
  pose proof (got_zalloc_relro m RC) as GOT.
  destruct (errmsg_cells m RC) as [_ TABE]. unfold Z_ERRMSG, Z_ERRMSG_PTRS in TABE. cbn [map] in TABE.
  pose proof (munch_refl [(S + 48, S + 88); (P, P + 212)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  do 5 zs.
  zs. if_cases K1; zify_cond K1.
  2: (zs; zs; if_cases K2; zify_cond K2).
  3: (zs; zs; if_cases K3; zify_cond K3).
  4: (zs; if_cases K4; zify_cond K4).
  5: (exfalso; destruct HNULL as [E|[E|[E|E]]]; subst; [apply K1| apply K2| apply K3| apply K4]; reflexivity).
  all: do 8 zs.
  all: change (ds_lit_bufsize (s_lbs (s_setup (orc jks) b cs 2 15 8) 8)) with 16384 in GA.
  all: replace (wz (bv_unsigned (zx32 (wz 16384)) ≪ 2)) with (wz 65536) in GA by (apply bv_eq; vm_compute; reflexivity).
  all: eapply K; [exact MU| exact WM| assumption| exact STK| exact FR| | | exact GD].
  all: [> exact ZS | unfold dinit_Af, dsA_rawx; exact GA
       | exact ZS | unfold dinit_Af, dsA_rawx; exact GA
       | exact ZS | unfold dinit_Af, dsA_rawx; exact GA
       | exact ZS | unfold dinit_Af, dsA_rawx; exact GA ].
Qed.

(** deflateEnd has returned (0x17d6c): Z_MEM_ERROR *)
Lemma dinit2_end_ret : forall (t0' t1' t2' a0 a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (m : mem),
  stk psegs m lo (bv_unsigned sp + -80) -> rw_cells psegs m (bv_unsigned sp + -80) FRC -> mem_inv psegs m ->
  (forall (a1' a2' a3' a4' a5' a6' a7' : word),
     evt psegs Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (-4)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7
                          s8 s9 s10 s11 t3' t4' t5' t6')
                     F (ret_pc ra) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR (wz (symaddr (Symbols.Plain.s_deflateInit2_ + 0x304)%Z)) (wz (bv_unsigned sp + -80)) gp tp t0' t1' t2' (wz S) (wz P) a0 a1 a2 a3 a4 a5 a6 a7
                       (wz (sg mod 2 ^ 64)) (wz lv) (wz (P + 5888)) (wz 2) (wz 15) (wz 8) s8 s9 s10 s11 t3' t4' t5' t6')
                  F (wz (symaddr (Symbols.Plain.s_deflateInit2_ + 0x304)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK FR MI K.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  do 13 zs. (* 1.4: + ld s8 *)
  release_frame FR STK (bv_unsigned sp).
  apply K.
Qed.
End MID.
