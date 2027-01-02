(** * GzW.DInit2: deflateInit2_(strm, level, Z_DEFLATED, 31, 8, strategy, version, 112) on gzio_fuzzer's image
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
(* reloc_lits: moved to the unpatched link (inv3) *)

    gz_init's call (gzwrite.c): windowBits MAX_WBITS + 16 (the gzip wrapper), memLevel DEF_MEM_LEVEL, zalloc /
    zfree / opaque NULL, any level and strategy (an invalid one gives Z_STREAM_ERROR).

    [dinit2_prefix]: from the entry (0x17a7c) to either the Z_STREAM_ERROR return or the first allocation, the
    call of strm->zalloc = zcalloc (at 0x17c24) for the state (1 x 5968 bytes).  On the way the stream gets
    msg = NULL, zalloc = zcalloc, zfree = zcfree, opaque = NULL (also on the error path: zlib sets them before
    it checks the parameters).

    1.4 (       , 2026-11-07): the prologue also saves s8 at 0(sp), so the frame's bottom slot is [C8 s8] and the
    success continuation no longer takes the 1.3.1 junk bytes of that slot (callers drop that binder);
    zcalloc / zcfree are formed pc-relative (auipc + add), so the prefix reads no GOT slot; the state is 5968
    bytes. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr Cells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_DINIT2 : Z := (symaddr Symbols.Plain.s_deflateInit2_).

(** the GOT entry deflateInit2_'s error path reads (0x2d630): z_errmsg. 1.4: zcalloc / zcfree are file-static and
    taken pc-relative, so they have no GOT slot. *)
Lemma got_zalloc_relro : forall m, relro_clean m ->
  rw_cells psegs m (symaddr (Symbols.Plain.Sec.s_got + 0x58)%Z) [C8 (wz (symaddr Symbols.Plain.s_z_errmsg))].
Proof.
  intros m RC. unfold relro_clean, RELRO_LO, RELRO_HI in RC.
  pose (cs := [C8 (wz (symaddr Symbols.Plain.s_z_errmsg))]).
  apply (InitMem.rw_cells_recast psegs m (symaddr (Symbols.Plain.Sec.s_got + 0x58)%Z) [CB 8 (cells_bytes cs)] cs).
  - apply (InitMem.rw_cells_image0 psegs m (symaddr (Symbols.Plain.Sec.s_got + 0x58)%Z) (cells_bytes cs)).
    + intros a Ha. apply RC. change (Z.of_nat (length (cells_bytes cs))) with 8 in Ha. lia.
    + vm_compute. reflexivity.
    + lia.
    + change (Z.of_nat (length (cells_bytes cs))) with 8. lia.
  - cbn. repeat split; exact I.
  - vm_compute. reflexivity.
  - reflexivity.
Qed.

(** the level after Z_DEFAULT_COMPRESSION (-1) *)
Definition dinit_lv (level : Z) : Z := if level =? -1 then 6 else level.

(** the parameters deflateInit2_ accepts, at windowBits 31 and memLevel 8 *)
Definition dinit_ok (level strategy : Z) : bool :=
  (0 <=? dinit_lv level) && (dinit_lv level <=? 9) && (0 <=? strategy) && (strategy <=? 4).

Lemma dinit_lv_range : forall level, - 2 ^ 31 <= level < 2 ^ 31 -> - 2 ^ 31 <= dinit_lv level < 2 ^ 31.
Proof. intros level H. unfold dinit_lv. destruct (Z.eqb_spec level (-1)); lia. Qed.

(** a C int read as a 64-bit unsigned is at most [k] (small) only if it is in [0, k] *)
Lemma int_ule_small : forall v k, - 2 ^ 31 <= v < 2 ^ 31 -> 0 <= k < 2 ^ 31 -> v mod 18446744073709551616 <= k -> 0 <= v <= k.
Proof.
  intros v k Hv Hk H. destruct (Z_lt_le_dec v 0) as [Hn|Hp].
  - replace (v mod 18446744073709551616) with (v + 18446744073709551616) in H by (apply Z.mod_unique with (-1); lia). lia.
  - rewrite Z.mod_small in H by lia. lia.
Qed.

Lemma dinit_ok_bad_sg : forall level strategy, - 2 ^ 31 <= strategy < 2 ^ 31 -> 4 < strategy mod 18446744073709551616 ->
  dinit_ok level strategy = false.
Proof.
  intros level strategy R K. destruct (dinit_ok level strategy) eqn:E; [|reflexivity]. exfalso.
  unfold dinit_ok in E. rewrite !andb_true_iff in E. destruct E as [[[_ _] E3] E4]. apply Z.leb_le in E3, E4.
  rewrite Z.mod_small in K by lia. lia.
Qed.

Lemma dinit_ok_bad_lv : forall level strategy, - 2 ^ 31 <= level < 2 ^ 31 -> 9 < dinit_lv level mod 18446744073709551616 ->
  dinit_ok level strategy = false.
Proof.
  intros level strategy R K. destruct (dinit_ok level strategy) eqn:E; [|reflexivity]. exfalso.
  unfold dinit_ok in E. rewrite !andb_true_iff in E. destruct E as [[[E1 E2] _] _]. apply Z.leb_le in E1, E2.
  rewrite Z.mod_small in K by lia. lia.
Qed.

Lemma dinit_ok_good : forall level strategy, - 2 ^ 31 <= level < 2 ^ 31 -> - 2 ^ 31 <= strategy < 2 ^ 31 ->
  strategy mod 18446744073709551616 <= 4 -> dinit_lv level mod 18446744073709551616 <= 9 ->
  dinit_ok level strategy = true /\ 0 <= strategy <= 4 /\ 0 <= dinit_lv level <= 9.
Proof.
  intros level strategy RL RS KS KL.
  pose proof (int_ule_small strategy 4 RS ltac:(lia) KS) as HS.
  pose proof (int_ule_small (dinit_lv level) 9 (dinit_lv_range level RL) ltac:(lia) KL) as HL.
  split; [|split; assumption]. unfold dinit_ok. rewrite !andb_true_iff, !Z.leb_le. lia.
Qed.

(** the stream's private cells from msg (offset 48) to opaque, after the prefix *)
Definition dinit_priv (jstate : word) : list cell :=
  [C8 (wz 0); C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)].

Lemma dinit2_prefix : forall (Q : machine_state -> Prop) (S level strategy V lo : Z) (jmsg jstate : word)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  - 2 ^ 31 <= level < 2 ^ 31 -> - 2 ^ 31 <= strategy < 2 ^ 31 ->
  0 < S -> S + 112 < 2 ^ 63 -> 0 < V -> V < 2 ^ 63 ->
  rw_cells psegs m (S + 48) [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0)] ->
  bytes_at psegs m V [Z_to_bv 8 49] ->
  relro_clean m ->
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2 ^ 63 -> mem_inv psegs m ->
  (S + 112 <= lo \/ bv_unsigned sp <= S) -> (V + 1 <= lo \/ bv_unsigned sp <= V) -> (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo -> (S + 112 <= 0x10000 \/ (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= S) ->
  (dinit_ok level strategy = false ->
   forall (a1 a2 a3 a4 a5 a6 a7 t0' t1' : word) (m' : mem),
     munch [(lo, bv_unsigned sp); (S + 48, S + 88)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     stk psegs m' lo (bv_unsigned sp) -> rw_cells psegs m' (S + 48) (dinit_priv jstate) ->
     evt psegs Q (MS (mkR ra sp gp tp t0' t1' t2 s0 s1 (wz (-2)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                     F (ret_pc ra) fc None m' (seg_rom psegs))) ->
  (dinit_ok level strategy = true ->
   forall (a3 a4 a5 a7 t0' t1' : word) (m' : mem),
     munch [(lo, bv_unsigned sp); (S + 48, S + 88)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     stk psegs m' lo (bv_unsigned sp + -80) ->
     rw_cells psegs m' (bv_unsigned sp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     rw_cells psegs m' (S + 48) (dinit_priv jstate) ->
     evt psegs Q (MS (mkR (wz (symaddr (Symbols.Plain.s_deflateInit2_ + 0x158)%Z)) (wz (bv_unsigned sp + -80)) gp tp t0' t1' t2 (wz S) s1 (wz 0) (wz 1) (wz 5968)
                          a3 a4 a5 (wz Z_ZCALLOC) a7 (wz (strategy mod 2 ^ 64)) (wz (dinit_lv level)) s4 (wz 2) (wz 15) (wz 8)
                          s8 s9 s10 s11 t3 t4 t5 t6)
                     F (wz Z_ZCALLOC) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz (level mod 2 ^ 64)) (wz 8) (wz 31) (wz 8) (wz (strategy mod 2 ^ 64))
                       (wz V) (wz 112) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz Z_DINIT2) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros RL RSG HS HS63 HV HV63 ZS VER RC STK LOSP SP63 MI SEP SEPV LOIMG SIMG KERR KOK.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUV : bv_unsigned (wz V) = V) by (apply unsigned_lit; lia).
  pose proof (got_zalloc_relro m RC) as GOT.
  assert (VERc : ro_cells psegs m V [CB 1 [Z_to_bv 8 49]]) by (split; [cbn; repeat split; exact I| exact VER]).
  clear VER.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S + 48, S + 88)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold Z_DINIT2.
  carve_frame 80%nat STK.
  do 11 zstep. (* 1.4: + sd s8,0(sp) *)
  (* version and stream size *)
  zstep. zstep. zstep. if_false.
  zstep. zstep. if_false.
  zstep. zstep. zstep. if_false.
  zstep. zstep. if_false.
  (* msg = NULL; zalloc = zcalloc, opaque = NULL; zfree = zcfree *)
  zs. zs. zs. if_true.
  zs. zs. zs. zs. zs. zs. if_false.
  zs. zs. zs. zs. zs.
  (* level == Z_DEFAULT_COMPRESSION: 6; both branches reach 0x17aec with a1 = the level *)
  destruct (Z.eq_dec level (-1)) as [LM1|LN1];
    [ assert (EC : negb (bv_eqb (wz (level mod 18446744073709551616)) (wz (-1))) = false) by (rewrite LM1; reflexivity);
      rewrite EC; cbv iota;
      zs; zs; if_true;
      assert (EA1 : wz 6 = wz (dinit_lv level mod 2 ^ 64)) by (unfold dinit_lv; rewrite LM1; reflexivity);
      rewrite EA1; clear EA1 EC
    | if_cases KL; zify_cond KL;
      [ | exfalso; apply LN1; destruct (Z_lt_le_dec level 0);
          [ replace (level mod 18446744073709551616) with (level + 18446744073709551616) in KL
              by (apply Z.mod_unique with (-1); lia); lia
          | rewrite Z.mod_small in KL by lia; lia ] ];
      zs; if_false;
      assert (EA1 : wz (level mod 18446744073709551616) = wz (dinit_lv level mod 2 ^ 64))
        by (unfold dinit_lv; replace (level =? -1) with false by (symmetry; apply Z.eqb_neq; exact LN1); reflexivity);
      rewrite EA1; clear EA1 ].
  (* windowBits 31 > 15: the gzip wrapper, wrap 2, windowBits 15 *)
  all: zs; zs; if_false.
  all: zs; zs; zs; zs; zs.
  all: if_cases KS; zify_cond KS.
  (* strategy out of 0..4 (goals 2 and 4): Z_STREAM_ERROR *)
  2,4: zs; zs; zs; zs; zs; zs; zs; zs; zs; zs; zs; zs; zs; (* 1.4: + ld s8 *)
       release_frame FR STK (bv_unsigned sp);
       eapply (KERR (dinit_ok_bad_sg level strategy RSG KS));
       [exact MU| exact WM| assumption| exact STK| unfold dinit_priv; exact ZS].
  (* the level out of 0..9 (goals 1 and 3 after the split): Z_STREAM_ERROR *)
  all: zs; zs; if_cases KLV; zify_cond KLV.
  1,3: zs; zs; zs; zs; zs; zs; zs; zs; zs; zs; zs; zs; (* 1.4: + ld s8 *)
       release_frame FR STK (bv_unsigned sp);
       eapply (KERR (dinit_ok_bad_lv level strategy RL KLV));
       [exact MU| exact WM| assumption| exact STK| unfold dinit_priv; exact ZS].
  (* accepted: method, memLevel, windowBits, then the state's allocation *)
  all: destruct (dinit_ok_good level strategy RL RSG KS KLV) as (OK & HSG & HLV).
  all: zs; zs; if_false.
  all: zs; zs; zs; if_false.
  all: zs; zs; zs; if_false.
  all: zs; zs; zs; zs; if_false.
  all: zs; zs; zs; zs; zs; zs; zs; zs; zs; zs.
  all: replace (ret_pc (wz Z_ZCALLOC)) with (wz Z_ZCALLOC) by (symmetry; apply ret_pc_even; [unfold Z_ZCALLOC; lia| reflexivity]).
  all: rewrite (Z.mod_small (dinit_lv level)) by lia.
  all: eapply (KOK OK); [exact MU| exact WM| assumption| exact STK| exact FR| unfold dinit_priv; exact ZS].
Qed.
