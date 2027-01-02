(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Zg_adler32_loops.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateSync RefInflateSafeD RefInflateSafeS2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit Z_dimgA Z_iimgA Z_infl_defsA Z_infl_proA2 Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_isync_defsA Zg_isync_pureA Zg_isync_s1A.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation wz := (Z_to_bv 64).

Local Ltac bf := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_false | ifF ] | _ => idtac end.
Local Ltac bt := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_true | ifT ] | _ => idtac end.

(** the segment's write set *)
Definition isy_drnW (L : ilay) (Fr : Z) : list (Z * Z) :=
  [(il_As L + 8, il_As L + 12); (il_As L + 96, il_As L + 108); (il_As L + 156, il_As L + 160); (Fr + 32, Fr + 36)].

(** buf's four bytes are addressable through the frame's shadow byte 04 *)
Lemma isy_buf_acc : forall (m : mem) Fr n, Fr mod 64 = 0 -> 0 <= Fr -> 0 <= n <= 4 ->
  rw_cells asegs m (shad Fr) ifake_sh -> acc asegs m (Fr + 32) n.
Proof.
  intros m Fr n F64 F0 Hn SH i Hi.
  pose proof (rw_cells_bytes m _ _ SH) as B. unfold ifake_sh in B. cbn [cells_bytes cbytes app] in B.
  exists (Z_to_bv 8 4). split.
  - replace (shad (Fr + 32 + i)) with (shad Fr + Z.of_nat 4) by (unfold shad; Z.div_mod_to_equations; lia).
    apply (bytes_at_nth1 asegs m (shad Fr) _ 4 (Z_to_bv 8 4) B). reflexivity.
  - right. change (bv_unsigned (Z_to_bv 8 4)) with 4. split; [lia|]. Z.div_mod_to_equations. lia.
Qed.

(** the bytes of a prefix of a cell list *)
Lemma rw_cells_prefix_bytes : forall (m : mem) A cs1 cs2, rw_cells asegs m A (cs1 ++ cs2) -> bytes_at asegs m A (cells_bytes cs1).
Proof. intros m A cs1 cs2 H. apply (proj1 (rw_cells_app m A cs1 cs2)) in H. exact (rw_cells_bytes m A cs1 (proj1 H)). Qed.

(* the shadow address of buf + i, as the frame's shadow base + 4 *)
Local Ltac sh3_fix Fr :=
  match goal with |- context [Z.shiftr ?x 3] =>
    replace (Z.shiftr x 3) with (Fr / 8 + 4) by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia) end.
(* (buf + i) & 7 = i *)
Local Ltac l7 := change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
Local Ltac land7_fix :=
  match goal with |- context [Z.land ?x 7] =>
    first [ replace (Z.land x 7) with 0 by l7 | replace (Z.land x 7) with 1 by l7
          | replace (Z.land x 7) with 2 by l7 | replace (Z.land x 7) with 3 by l7 ] end.

(* one turn of the drain loop, up to its closing `bnez t4`:
   srl t6,a5,3 ; add t6,t6,s10 ; lb t6,0(t6) ; bnez t6 (taken: 04) ; and s4,a5,7 ; blt s4,t6 (taken) ;
   sb t3,0(t5) ; srl t3,t3,8 ; add a5,a5,1 ; add t5,t5,1 ; addw t4,t4,8 ; add a7,a7,1 ; bnez t4 *)
Local Ltac drain_turn Fr :=
  zstep; sh3_fix Fr; zstep; replace (Fr / 8 + 4 + SHB) with (Fr / 8 + SHB + 4) by lia; zstep; zstep; bt;
  zstep; land7_fix; zstep; bt;
  ls; zstep; zstep; zstep; zstep; zstep; zstep.

(* before the loop: lbu a7,0(t2) ; bnez a7 ; ld t3,0(a4) ; add t0,s8,32 ; negw t4,a5 ; mv t5,t0 ; mv a5,t0 *)
Local Ltac d_pre := zstep; zstep; bf; zstep; zstep; zstep; zstep; zstep.
(* after it: j 0xa2448 ; lbu a5,0(t2) ; bnez a5 ; sd t3,0(a4) ; lb a4,0(t1) ; bnez a4 ; li a5,0 ; li a4,0 ; sw zero,0(a3) ; li t1,4 *)
Local Ltac d_post := zstep; zstep; zstep; bf; lstep; zstep; zstep; bf; zstep; zstep; lstep; zstep.
(* the join 0xa24e0: srl a3,a2,3 ; add a3,a3,s10 ; lb a3,0(a3) ; bnez a3 ; sw a4,0(a2) (have := got) *)
Local Ltac d_tail := zstep; zstep; zstep; zstep; bf; lstep.

(* the search over the drained bytes: the first cells of BUF are the k bytes *)
Local Ltac s1_call_with BUF SHF MI F64 Fr mm D CS rest Kz :=
  eapply evt_cut;
  [ eapply evt_eq;
    [| eapply (isy_s1_loop D) with (p := Fr + 32) (idx := 0) (n := Kz) (got := 0);
       [ rewrite Z.add_0_r; exact (rw_cells_prefix_bytes mm (Fr + 32) CS rest BUF)
       | rewrite Z.add_0_r; apply isy_buf_acc; [exact F64 | lia | cbn [length]; lia | exact SHF]
       | discriminate | lia | lia | cbn [length]; lia | cbn [length]; lia | lia | lia | exact MI ] ];
    zreg_eq
  | ].
Local Ltac s1_call BUF SHF MI F64 Fr :=
  lazymatch type of BUF with
  | rw_cells _ ?mm _ (C1 ?c0 :: C1 ?c1 :: C1 ?c2 :: C1 ?c3 :: ?rest) =>
      s1_call_with BUF SHF MI F64 Fr mm (c0 :: c1 :: c2 :: c3 :: @nil byte) [C1 c0; C1 c1; C1 c2; C1 c3] rest 4
  | rw_cells _ ?mm _ (C1 ?c0 :: C1 ?c1 :: C1 ?c2 :: ?rest) =>
      s1_call_with BUF SHF MI F64 Fr mm (c0 :: c1 :: c2 :: @nil byte) [C1 c0; C1 c1; C1 c2] rest 3
  | rw_cells _ ?mm _ (C1 ?c0 :: C1 ?c1 :: ?rest) =>
      s1_call_with BUF SHF MI F64 Fr mm (c0 :: c1 :: @nil byte) [C1 c0; C1 c1] rest 2
  | rw_cells _ ?mm _ (C1 ?c0 :: ?rest) =>
      s1_call_with BUF SHF MI F64 Fr mm (c0 :: @nil byte) [C1 c0] rest 1
  end.

(* the end at cut E for a state not in SYNC with bits = 8 Kn + r *)
Local Ltac d_close s r EB MNS GA BUF SHF ZS MU WM Kn :=
  apply evt_done;
  destruct (rw_cells_forget asegs _ _ _ BUF) as (?hb' & ?BUF');
  do 14 eexists;
  split; [zreg_eq|]; split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [exact ZS|];
  split; [ rewrite (sync_enter_run s Kn r MNS EB ltac:(lia)); unfold isA_cells; cbn [Z_irep.win_addr ZG_irep.cp_addr];
           cbn [bz8 map] in GA; rewrite ?bz_byte in GA; exact GA |];
  split; [eassumption | exact SHF].

Section ISYD.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma isy_wD : forall (lo Fr : Z) (L : ilay) (s : inflate_state) (hb : list byte)
    (x1 sp' gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31 : word) (Σ : rts RT) F fc (m : mem),
  let S := il_S L in let As := il_As L in
  ilay_okA haII L s ->
  HEAD <= is_mode s <= SYNC -> 0 <= is_bits s < 40 -> 0 <= is_hold s < 2^64 ->
  0x7fff7f800000 <= lo -> As + 7176 <= lo -> S + 112 <= lo ->
  0x61a000 <= Fr -> Fr mod 64 = 0 -> (Fr + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr) -> Fr + 64 <= lo -> Fr + 64 < 2^47 ->
  apart Fr 64 As 7176 -> (As + 7176 <= shad Fr \/ shad Fr + 8 <= As) ->
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (As, 7176) (rt_live RT Σ) -> In (Fr, 0%nat) (rt_frames RT Σ) ->
  zsh asegs m S 14 ->
  rw_cells asegs m As (isA_cells haII L s) ->
  rw_cells asegs m (Fr + 32) [CB 4 hb] -> rw_cells asegs m (shad Fr) ifake_sh ->
  evt asegs (fun ms => exists (m' : mem) (hb' : list byte) (y5 y6 y7 y13 y14 y15 y17 y20 y28 y29 y30 y31 : word),
      ms = MS (mkR (wz (Z.shiftr (As + 8) 3 + SHB)) sp' gp tp y5 y6 y7 x8 x9 x10 x11 (wz (As + 156)) y13 y14 y15 x16 y17
                   x18 x19 y20 (wz As) x22 (wz (As + 8)) (wz Fr) x25 (wz SHB) x27 y28 y29 y30 y31)
              F (wz ISY_E) fc None m' (seg_rom asegs)
      /\ munch (isy_drnW L Fr) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ zsh asegs m' S 14
      /\ rw_cells asegs m' As (isA_cells haII L (sync_enter s))
      /\ rw_cells asegs m' (Fr + 32) [CB 4 hb'] /\ rw_cells asegs m' (shad Fr) ifake_sh)
    (MS (mkR x1 sp' gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz As) x22 x23 (wz Fr) x25 (wz SHB) x27 x28 x29 x30 x31)
        F (wz ISY_B) fc None m (seg_rom asegs)).
Proof using AF.
  intros until m. cbv zeta. intros LAY MR BR HR LOS AsLO SLO F0 F64 FHI FLO FH APF SHAS MI HA LOW IN INF ZS GA BUF SHF.
  unfold ISY_B, ifake_sh, isy_drnW in *. unfold HEAD, SYNC in MR. unfold apart in APF.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof LAY as (_ & _ & AP & SHA & SHS & _). unfold apart, sh_apart in AP, SHA, SHS.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. pose proof (shad_range Fr ltac:(lia)) as SRF. unfold SHB, K_HIGH_SHADOW_hi in SR, SRF.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (F0' : 0 <= Fr) by lia.
  pose proof F64 as F64m.
  unfold shad in SHF, SRF, SHAS.
  pose proof (eq_refl : SHB = 2147450880) as ESHB.
  assert (SEPH : Fr + 64 <= Fr / 8 + SHB \/ Fr / 8 + SHB + 8 <= Fr) by (rewrite ESHB; Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(il_As L + 8, il_As L + 12); (il_As L + 96, il_As L + 108); (il_As L + 156, il_As L + 160); (Fr + 32, Fr + 36)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(il_As L + 8, il_As L + 12); (il_As L + 96, il_As L + 108); (il_As L + 156, il_As L + 160); (Fr + 32, Fr + 36)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; right; right; left; exists (il_As L), 7176; split; [exact IN| lia]|].
    apply wclient_cons; [intros x Hx; right; right; left; exists (il_As L), 7176; split; [exact IN| lia]|].
    apply wclient_cons; [intros x Hx; right; right; left; exists (il_As L), 7176; split; [exact IN| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists Fr, 0%nat. split; [exact INF| change (fs_size 0) with 64; lia]. }
  unfold isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  apply (rw_cells_split_CB asegs _ _ [] 4 _ [] [1; 1; 1; 1]%nat) in BUF; [| reflexivity]. cbn [mk_CB_cells app] in BUF.
  assert (EX : exists b8 r, is_bits s = b8 + r /\ 0 <= r < 8 /\ (b8 = 0 \/ b8 = 8 \/ b8 = 16 \/ b8 = 24 \/ b8 = 32)).
  { exists (8 * (is_bits s / 8)), (is_bits s mod 8).
    pose proof (Z.div_mod (is_bits s) 8 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound (is_bits s) 8 ltac:(lia)) as MB.
    assert (0 <= is_bits s / 8 < 5) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    split; [lia|]. split; [lia|]. lia. }
  destruct EX as (b8 & r & EB & R8 & B8c).
  assert (B8m : b8 mod 8 = 0) by (destruct B8c as [-> | [-> | [-> | [-> | ->]]]]; reflexivity).
  assert (B8r : 0 <= b8 <= 32) by lia.
  zhide.
  (* add s7,s5,8 ; srl a2,s7,3 ; add ra,a2,s10 ; lb a2,0(ra) ; bnez a2 ; lw a3,0(s7) (mode) *)
  zstep. zstep. zstep. zstep. zstep. bf. zstep. rewrite (sx32_wz (is_mode s)) by lia.
  (* lui a2,4 ; addw a4,a2,-173 ; add a2,s5,156 ; beq a3,a4 (-> E when mode = SYNC) *)
  zstep. zstep. zstep. zstep. br_cases KM.
  { (* mode = SYNC: nothing to do *)
    apply evt_done.
    destruct (rw_cells_forget asegs _ _ _ BUF) as (hb' & BUF').
    do 14 eexists.
    split; [zreg_eq|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ZS|].
    split; [rewrite (sync_enter_sync s ltac:(unfold SYNC; lia)); unfold isA_cells; cbn [Z_irep.win_addr ZG_irep.cp_addr]; exact GA|].
    split; [exact BUF'| exact SHF]. }
  assert (MNS : is_mode s <> SYNC) by (unfold SYNC; lia).
  (* lb a3,0(ra) ; bnez a3 ; lui a4,4 ; add a3,s5,104 ; add a4,a4,-193 ; srl t1,a3,3 ; add a4,a4,20 ; sw a4,8(s5) (mode := SYNC) *)
  zstep. zstep. bf. zstep. zstep. zstep. zstep. zstep. lstep.
  (* add t1,t1,s10 ; lb a4,0(t1) ; bnez a4 ; add a4,s5,96 ; srl t2,a4,3 ; add t2,t2,s10 ; lbu a5,0(t2) ; bnez a5 *)
  zstep. zstep. zstep. bf. zstep. zstep. zstep. zstep. zstep. bf.
  (* lwu a5,104(s5) (bits) ; ld a7,0(a4) (hold) ; and t0,a5,7 ; srl a7,a7,t0 ; and a5,a5,-8 ; sd a7,0(a4) (hold >>= bits & 7) *)
  zstep. rewrite (zx32_wz (is_bits s)) by lia. rewrite EB.
  zstep. zstep. rewrite ?unsigned_lit by lia. rewrite (bits_low b8 r) by lia.
  zstep. rewrite (land63_id r) by lia.
  zstep. rewrite ?unsigned_lit by lia. rewrite (bits_high b8 r) by lia. lstep.
  (* beqz a5 *)
  zstep.
  destruct B8c as [-> | [-> | [-> | [-> | ->]]]].
  - (* no whole byte: lb a4,0(t1) ; bnez a4 ; li a4,0 ; sw zero,0(a3) (bits := 0) *)
    bt. zstep. zstep. bf. zstep. lstep.
    d_tail. d_close s r EB MNS GA BUF SHF ZS MU WM 0%nat.
  - (* one byte *)
    bf. d_pre. drain_turn Fr. bf. d_post.
    s1_call BUF SHF MI F64m Fr. intros ms' (x7' & x13' & x28' & ->). unfold ISY_J.
    d_tail. d_close s r EB MNS GA BUF SHF ZS MU WM 1%nat.
  - (* two bytes *)
    bf. d_pre. drain_turn Fr. bt. drain_turn Fr. bf. d_post.
    s1_call BUF SHF MI F64m Fr. intros ms' (x7' & x13' & x28' & ->). unfold ISY_J.
    d_tail. d_close s r EB MNS GA BUF SHF ZS MU WM 2%nat.
  - (* three bytes *)
    bf. d_pre. drain_turn Fr. bt. drain_turn Fr. bt. drain_turn Fr. bf. d_post.
    s1_call BUF SHF MI F64m Fr. intros ms' (x7' & x13' & x28' & ->). unfold ISY_J.
    d_tail. d_close s r EB MNS GA BUF SHF ZS MU WM 3%nat.
  - (* four bytes *)
    bf. d_pre. drain_turn Fr. bt. drain_turn Fr. bt. drain_turn Fr. bt. drain_turn Fr. bf. d_post.
    s1_call BUF SHF MI F64m Fr. intros ms' (x7' & x13' & x28' & ->). unfold ISY_J.
    d_tail. d_close s r EB MNS GA BUF SHF ZS MU WM 4%nat.
Qed.

End ISYD.
