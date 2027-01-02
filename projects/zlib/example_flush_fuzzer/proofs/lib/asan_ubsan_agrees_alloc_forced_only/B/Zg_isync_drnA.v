(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Zg_adler32_loops.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateSync RefInflateSafeD RefInflateSafeS2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Zg_isync_pureA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_dimgA Z_iimgA Zg_isync_defsA Zg_isync_s1A.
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
Local Notation mem := (word -> option byte).

Local Ltac bf := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_false | ifF ] | _ => idtac end.
Local Ltac bt := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_true | ifT ] | _ => idtac end.

(* a byte store of a register's low byte *)
Local Ltac sb_fix := lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) => rewrite (le1_lit z); mem_after_store
  end.
Local Ltac ls := lstep; try sb_fix.

(** the segment's write set *)
Definition isy_drnW (L : ilay) (spb : Z) : list (Z * Z) :=
  [(il_As L + 8, il_As L + 12); (il_As L + 96, il_As L + 108); (il_As L + 156, il_As L + 160); (spb + 36, spb + 40)].

(** the bytes of a prefix of a cell list, on the both image *)
Lemma rw_cells_prefix_bytesB : forall (m : mem) A cs1 cs2, rw_cells bsegs m A (cs1 ++ cs2) -> bytes_at bsegs m A (cells_bytes cs1).
Proof. intros m A cs1 cs2 [[_ B] _]. rewrite cells_bytes_app in B. apply bytes_at_app in B. exact (proj1 B). Qed.

(* the first byte: lbu a7,0(a6) ; bnez a7 ; ld a7,0(a3) ; srl t0,a7,8 ; sd t0,0(a3) ; lb t1,0(a5) ; sb a7,36(sp) ; bnez t1 ;
   lw t1,0(a2) ; addw t1,t1,-8 ; li t2,8 ; sw t1,0(a2) ; bltu t1,t2 *)
Local Ltac d_b1 :=
  zstep; zstep; bf; zstep; zstep; rewrite ?unsigned_lit by lia; lstep; zstep; ls; zstep; bf;
  zstep; rewrite ?(sx32_wz _) by lia; zstep; zstep; lstep; zstep.
(* the second and third: lbu t1,0(a6) ; sb t0,37(sp) ; bnez t1 ; srl t0,a7,16 ; sd t0,0(a3) ; lb t1,0(a5) ; bnez t1 ;
   lw t1,0(a2) ; addw t1,t1,-8 ; li t2,8 ; sw t1,0(a2) ; bltu t1,t2 *)
Local Ltac d_b23 :=
  zstep; ls; zstep; bf; zstep; rewrite ?unsigned_lit by lia; lstep; zstep; zstep; bf;
  zstep; rewrite ?(sx32_wz _) by lia; zstep; zstep; lstep; zstep.
(* the fourth: lbu a6,0(a6) ; sb t0,39(sp) ; bnez a6 ; srl a6,a7,32 ; sd a6,0(a3) ; lb a3,0(a5) ; bnez a3 ; lw a3,0(a2) ;
   addw a3,a3,-8 ; li a5,7 ; sw a3,0(a2) ; bltu a5,a3 (UBSan: a fifth byte; not taken) ; li a5,4 ; j *)
Local Ltac d_b4 :=
  zstep; ls; zstep; bf; zstep; rewrite ?unsigned_lit by lia; lstep; zstep; zstep; bf;
  zstep; rewrite ?(sx32_wz _) by lia; zstep; zstep; lstep; zstep; bf; zstep; zstep.
(* 0xa4b1c: add a2,s4,156 ; srl a3,a2,3 ; add a3,a3,s5 ; lb a3,0(a3) ; bnez a3 ; li a6,0 ; li a3,0 ; sw zero,0(a2) ;
   add a7,sp,36 ; li t0,4 *)
Local Ltac d_post := zstep; zstep; zstep; zstep; zstep; bf; zstep; zstep; lstep; zstep; zstep.
(* the join 0xa4b84: srl a5,a2,3 ; add a5,a5,s5 ; lb a5,0(a5) ; bnez a5 ; sw a3,0(a2) (have := got) *)
Local Ltac d_tail := zstep; zstep; zstep; zstep; bf; lstep.

(* the search over the drained bytes: the first cells of BUF are the k bytes *)
Local Ltac s1_call_with BUF MI spb mm D CS rest Kz :=
  eapply evt_cut;
  [ eapply evt_eq;
    [| eapply (isy_s1_loop D) with (p := spb + 36) (idx := 0) (n := Kz) (got := 0);
       [ rewrite Z.add_0_r; exact (rw_cells_prefix_bytesB mm (spb + 36) CS rest BUF)
       | discriminate | lia | lia | cbn [length]; lia | cbn [length]; lia | lia | lia | exact MI ] ];
    zreg_eq
  | ].
Local Ltac s1_call BUF MI spb :=
  lazymatch type of BUF with
  | rw_cells _ ?mm _ (C1 ?c0 :: C1 ?c1 :: C1 ?c2 :: C1 ?c3 :: ?rest) =>
      s1_call_with BUF MI spb mm (c0 :: c1 :: c2 :: c3 :: @nil byte) [C1 c0; C1 c1; C1 c2; C1 c3] rest 4
  | rw_cells _ ?mm _ (C1 ?c0 :: C1 ?c1 :: C1 ?c2 :: ?rest) =>
      s1_call_with BUF MI spb mm (c0 :: c1 :: c2 :: @nil byte) [C1 c0; C1 c1; C1 c2] rest 3
  | rw_cells _ ?mm _ (C1 ?c0 :: C1 ?c1 :: ?rest) =>
      s1_call_with BUF MI spb mm (c0 :: c1 :: @nil byte) [C1 c0; C1 c1] rest 2
  | rw_cells _ ?mm _ (C1 ?c0 :: ?rest) =>
      s1_call_with BUF MI spb mm (c0 :: @nil byte) [C1 c0] rest 1
  end.

(* the model's nested byte shifts as one shift *)
Local Ltac sh_fold :=
  rewrite ?Z.shiftr_shiftr by lia;
  try change (8 + 8 + 8 + 8) with 32; try change (8 + 8 + 8) with 24; try change (8 + 8) with 16.

(* the end at cut E for a state not in SYNC with bits = 8 Kn + r; Hs = hold >> r *)
Local Ltac d_close s r EB EHs MNS GA BUF ZS ZA MU WM Kn :=
  apply evt_done;
  destruct (rw_cells_forget bsegs _ _ _ BUF) as (?hb' & ?BUF');
  do 10 eexists;
  split; [zreg_eq|]; split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [exact ZS|]; split; [exact ZA|];
  split; [ rewrite (sync_enter_run s Kn r MNS EB ltac:(lia)); rewrite <- EHs;
           unfold isA_cells; cbn [Z_irep.win_addr ZG_irep.cp_addr]; ired; cbn [shr8n drain_bytes]; sh_fold;
           cbn [bz8 map] in GA; rewrite ?bz_byte in GA; exact GA
         | eassumption ].

Lemma isy_wD : forall (spb : Z) (L : ilay) (s : inflate_state) (hb : list byte)
    (x1 gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) F fc (m : mem),
  let S := il_S L in let As := il_As L in
  ilay_okA haII L s ->
  HEAD <= is_mode s <= SYNC -> 0 <= is_bits s < 40 -> 0 <= is_hold s < 2^64 ->
  0x7fff7f800000 <= spb -> spb + 144 < 2^63 -> As + 7176 <= spb ->
  (As + 7176 <= shad As \/ shad As + 897 <= As) ->
  mem_inv bsegs m ->
  zsh bsegs m S 14 -> zsh bsegs m As 897 ->
  rw_cells bsegs m As (isA_cells haII L s) ->
  rw_cells bsegs m (spb + 36) [CB 4 hb] ->
  evt bsegs (fun ms => exists (m' : mem) (hb' : list byte) (y5 y6 y7 y12 y13 y15 y16 y17 : word),
      ms = MS (mkR x1 (wz spb) gp tp y5 y6 y7 x8 x9 x10 x11 y12 y13 x14 y15 y16 y17
                   x18 (wz (As + 8)) (wz As) (wz SHB) x22 (wz (Z.shiftr (As + 8) 3 + SHB)) x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz ISY_E) fc None m' (seg_rom bsegs)
      /\ munch (isy_drnW L spb) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ zsh bsegs m' S 14 /\ zsh bsegs m' As 897
      /\ rw_cells bsegs m' As (isA_cells haII L (sync_enter s))
      /\ rw_cells bsegs m' (spb + 36) [CB 4 hb'])
    (MS (mkR x1 (wz spb) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz As) (wz SHB) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz ISY_B) fc None m (seg_rom bsegs)).
Proof.
  intros until m. cbv zeta. intros LAY MR BR HR LOS SPH AsLO SAA MI ZS ZA GA BUF.
  unfold ISY_B, ISY_E, isy_drnW in *. unfold HEAD, SYNC in MR.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof LAY as (_ & _ & AP & SHA & SHS & _). unfold apart, sh_apart in AP, SHA, SHS.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. pose proof (shad_range (il_As L) ltac:(lia)) as SRA. unfold K_HIGH_SHADOW_hi in SR, SRA.
  pose proof (eq_refl : SHB = 2147450880) as ESHB.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  assert (EUB : bv_unsigned (wz spb) = spb) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(il_As L + 8, il_As L + 12); (il_As L + 96, il_As L + 108); (il_As L + 156, il_As L + 160); (spb + 36, spb + 40)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  unfold isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  apply (rw_cells_split_CB bsegs _ _ [] 4 _ [] [1; 1; 1; 1]%nat) in BUF; [| reflexivity]. cbn [mk_CB_cells app] in BUF.
  assert (EX : exists b8 r, is_bits s = b8 + r /\ 0 <= r < 8 /\ (b8 = 0 \/ b8 = 8 \/ b8 = 16 \/ b8 = 24 \/ b8 = 32)).
  { exists (8 * (is_bits s / 8)), (is_bits s mod 8).
    pose proof (Z.div_mod (is_bits s) 8 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound (is_bits s) 8 ltac:(lia)) as MB.
    assert (0 <= is_bits s / 8 < 5) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    split; [lia|]. split; [lia|]. lia. }
  destruct EX as (b8 & r & EB & R8 & B8c).
  assert (B8m : b8 mod 8 = 0) by (destruct B8c as [-> | [-> | [-> | [-> | ->]]]]; reflexivity).
  assert (B8r : 0 <= b8 <= 32) by lia.
  assert (HSR : 0 <= Z.shiftr (is_hold s) r < 2^64).
  { rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
    assert (1 <= 2 ^ r) by (apply (Z.pow_le_mono_r 2 0 r); lia). nia. }
  zhide.
  (* add s3,s4,8 ; srl a2,s3,3 ; add s7,a2,s5 ; lb a2,0(s7) ; bnez a2 ; lw a2,0(s3) (mode) *)
  zstep. zstep. zstep. zstep. zstep. bf. zstep. rewrite (sx32_wz (is_mode s)) by lia.
  (* lui a3,4 ; addw a3,a3,-173 ; beq a2,a3 (-> E when mode = SYNC) *)
  zstep. zstep. zstep. br_cases KM.
  { (* mode = SYNC: nothing to do *)
    apply evt_done.
    destruct (rw_cells_forget bsegs _ _ _ BUF) as (hb' & BUF').
    do 10 eexists.
    split; [zreg_eq|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ZS|]. split; [exact ZA|].
    split; [rewrite (sync_enter_sync s ltac:(unfold SYNC; lia)); unfold isA_cells; cbn [Z_irep.win_addr ZG_irep.cp_addr]; exact GA|].
    exact BUF'. }
  assert (MNS : is_mode s <> SYNC) by (unfold SYNC; lia).
  (* lb a2,0(s7) ; bnez a2 ; lui a3,4 ; add a2,s4,104 ; add a3,a3,-193 ; srl a5,a2,3 ; add a3,a3,20 ; sw a3,8(s4) (mode := SYNC) *)
  zstep. zstep. bf. zstep. zstep. zstep. zstep. zstep. lstep.
  (* add a5,a5,s5 ; lb a3,0(a5) ; bnez a3 ; add a3,s4,96 ; srl a6,a3,3 ; add a6,a6,s5 ; lbu a7,0(a6) ; bnez a7 *)
  zstep. zstep. zstep. bf. zstep. zstep. zstep. zstep. zstep. bf.
  (* lwu a7,0(a2) (bits) ; ld t0,0(a3) (hold) ; li t1,7 ; and t2,a7,7 ; srl t0,t0,t2 ; and t2,a7,-8 ;
     sw t2,0(a2) (bits -= bits & 7) ; sd t0,0(a3) (hold >>= bits & 7) *)
  zstep. rewrite (zx32_wz (is_bits s)) by lia. rewrite EB.
  zstep. zstep. zstep. rewrite ?unsigned_lit by lia. rewrite (bits_low b8 r) by lia.
  zstep. rewrite (land63_id r) by lia.
  zstep. rewrite ?unsigned_lit by lia. rewrite (bits_high b8 r) by lia.
  lstep. lstep.
  remember (Z.shiftr (is_hold s) r) as Hs eqn:EHs.
  (* bgeu t1,a7 (7 >= bits: no whole byte) *)
  zstep.
  destruct B8c as [-> | [-> | [-> | [-> | ->]]]].
  - (* no whole byte: add a2,s4,156 ; srl a3,a2,3 ; add a3,a3,s5 ; lb a3,0(a3) ; bnez a3 ; li a3,0 ; sw zero,0(a2) ; j *)
    br_true. zstep. zstep. zstep. zstep. zstep. bf. zstep. lstep. zstep.
    d_tail. d_close s r EB EHs MNS GA BUF ZS ZA MU WM 0%nat.
  - (* one byte *)
    br_false. d_b1. bt. zstep. zstep. d_post.
    s1_call BUF MI spb. intros ms' (x6' & x7' & ->). unfold ISY_J.
    d_tail. d_close s r EB EHs MNS GA BUF ZS ZA MU WM 1%nat.
  - (* two bytes *)
    br_false. d_b1. bf. d_b23. bt. zstep. zstep. d_post.
    s1_call BUF MI spb. intros ms' (x6' & x7' & ->). unfold ISY_J.
    d_tail. d_close s r EB EHs MNS GA BUF ZS ZA MU WM 2%nat.
  - (* three bytes *)
    br_false. d_b1. bf. d_b23. bf. d_b23. bt. zstep. d_post.
    s1_call BUF MI spb. intros ms' (x6' & x7' & ->). unfold ISY_J.
    d_tail. d_close s r EB EHs MNS GA BUF ZS ZA MU WM 3%nat.
  - (* four bytes *)
    br_false. d_b1. bf. d_b23. bf. d_b23. bf. d_b4. d_post.
    s1_call BUF MI spb. intros ms' (x6' & x7' & ->). unfold ISY_J.
    d_tail. d_close s r EB EHs MNS GA BUF ZS ZA MU WM 4%nat.
Qed.
