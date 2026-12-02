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
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit Z_dimgA Z_iimgA Z_infl_defsA Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_isync_defsA Zg_isync_pureA Zg_iresetGA.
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

Local Ltac show_regs tag :=
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) =>
      idtac "ISY-REGS" tag "pc=" pc "x10=" x10 "x11=" x11 "x12=" x12 "x13=" x13 "x14=" x14 "x15=" x15 "x16=" x16 end).
Local Ltac show_hyp tag H := let T := type of H in idtac "ISY-HYP" tag T.

(** the frame slots 24 .. 88 as W4 left them at the call of inflateReset *)
Definition isy_slotsR (L : ilay) (Fr to fl : Z) : list cell :=
  [C8 (wz (il_As L + 28)); C8 (wz to); C8 (wz (il_S L + 40)); C8 (wz fl); C8 (wz (Z.shiftr (il_As L + 28) 3 + SHB));
   C8 (wz (il_As L + 8)); C8 (wz (Z.shiftr (il_As L + 8) 3 + SHB)); C8 (wz Fr); C8 (wz (il_As L))].

(** the segment's write set *)
Definition isy_rstW (L : ilay) : list (Z * Z) := [(il_As L + 8, il_As L + 32); (il_S L, il_S L + 112)].

(** the state at the exit: flags restored, wrap masked, mode TYPE *)
Definition isy_rst_st (s : inflate_state) (fl : Z) : inflate_state :=
  iset_mode (iset_wrap (iset_flags s fl) (Z.land (is_wrap s) (-5))) TYPE.

(** `and a3,a3,-5` on a 64-bit register: the mask is 2^64 - 5 *)
Lemma land_m5 : forall w, 0 <= w < 2^64 -> Z.land w 18446744073709551611 = Z.land w (-5).
Proof.
  intros w H.
  replace (Z.land w (-5)) with (Z.land (Z.land w (Z.ones 64)) (-5)) by (rewrite (land_ones64 w) by lia; reflexivity).
  rewrite <- Z.land_assoc. reflexivity.
Qed.

Section ISYR.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma isy_wR : forall (lo spb f Fr : Z) (k : nat) (L : ilay) (s : inflate_state) (ni ai ti no ao to fl adler : Z) (p1 p2 p3 : list byte) (resv : word)
    (x1 sp' gp tp x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x24 x25 x27 x28 x29 x30 x31 : word) (Σ : rts RT) F fc (m : mem),
  let S := il_S L in let As := il_As L in
  ilay_okA haII L s ->
  0 <= fl < 2^31 -> 0 <= is_wrap s < 2^31 -> 0 < is_wbits s < 2^31 ->
  0x7fff7f800000 <= lo -> lo <= spb -> spb + 240 < 2^47 -> S + 112 <= lo -> As + 7176 <= lo ->
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (As, 7176) (rt_live RT Σ) ->
  In (f, k) (rt_frames RT Σ) -> f <= S -> S + 112 <= f + fs_size k - 8 ->
  rw_cells asegs m S (zs_pub ni ai 0 no ao 0 p1 p2 ++ irg_priv0 L adler p3 resv) -> zsh asegs m S 14 ->
  rw_cells asegs m As (isA_cells haII L s) ->
  rw_cells asegs m (spb + 24) (isy_slotsR L Fr to fl) ->
  evt asegs (fun ms => exists (m' : mem),
      munch (isy_rstW L) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' S (zs_pub ni ai ti no ao to p1 p2 ++ irg_priv0 L adler p3 resv)
      /\ zsh asegs m' S 14
      /\ rw_cells asegs m' As (isA_cells haII L (isy_rst_st s fl))
      /\ exists y5 y6 y7 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y28 y29 y30 y31 : word,
         ms = MS (mkR x1 sp' gp tp y5 y6 y7 x8 (wz spb) (wz Fr) (wz 0) y12 y13 y14 y15 y16 y17
                      (wz S) x19 y20 y21 y22 y23 x24 x25 (wz SHB) x27 y28 y29 y30 y31)
                 F (wz ISY_X) fc None m' (seg_rom asegs))
    (MS (mkR x1 sp' gp tp x5 x6 x7 x8 (wz spb) x10 x11 x12 x13 x14 x15 x16 x17
             (wz S) x19 (wz (Z.shiftr (S + 16) 3 + SHB)) (wz (S + 16)) (wz ti) (wz (Z.shiftr (S + 40) 3 + SHB))
             x24 x25 (wz SHB) x27 x28 x29 x30 x31)
        F (wz ISY_RST_RA) fc None m (seg_rom asegs)).
Proof using AF.
  intros until m. cbv zeta. intros LAY FLR WR WBR LOS LOB SPH SLO AsLO MI HA LOW IN INf fS Sf CELLS ZS GA SL.
  unfold ISY_RST_RA, ISY_X, isy_slotsR, isy_rstW in *.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof LAY as (_ & _ & AP & SHA & SHS & _). unfold apart, sh_apart in AP, SHA, SHS.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EUB : bv_unsigned (wz spb) = spb) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (il_S L)) = il_S L) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(il_As L + 8, il_As L + 32); (il_S L, il_S L + 112)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(il_As L + 8, il_As L + 32); (il_S L, il_S L + 112)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; right; right; left; exists (il_As L), 7176; split; [exact IN| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists f, k. split; [exact INf| lia]. }
  unfold zs_pub, irg_priv0 in CELLS. cbn [app] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  unfold isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  (* lbu a0,0(s4) ; bnez ; sd s6,0(s5) (total_in := in) *)
  zstep. zstep. bf. lstep.
  (* lbu a0,0(s7) ; ld a5,72(s1) ; bnez ; ld a0,40(s1) ; ld a1,32(s1) ; sd a1,0(a0) (total_out := out) *)
  zstep. zstep. zstep. bf. zstep. zstep. lstep.
  (* ld a0,56(s1) ; lb a1,0(a0) ; ld a0,80(s1) ; ld a6,88(s1) ; bnez a1 ; ld a4,48(s1) ; sw a4,28(a6) (flags := flags) *)
  zstep. zstep. zstep. zstep. zstep. bf. zstep. lstep.
  (* add a1,a6,16 ; li a3,-1 ; srl a2,a1,3 ; beq a4,a3 (flags == -1: not taken) *)
  zstep. zstep. zstep. zstep. br_false.
  (* add a3,a2,s10 ; lb a3,0(a3) ; bnez ; lw a3,0(a1) (wrap) ; and a3,a3,-5 ; j *)
  zstep. zstep. zstep. bf. zstep. rewrite (sx32_wz (is_wrap s)) by lia. zstep. zstep.
  (* add a2,a2,s10 ; lb a2,0(a2) ; bnez ; sw a3,16(a6) (wrap &= ~4) *)
  zstep. zstep. zstep. bf. lstep.
  (* add s5,a6,68 ; srl s7 ; add s7 ; lb a1,0(s7) ; bnez ; lw a1,0(s5) (wbits) ; bnez a1 (taken: wbits <> 0) *)
  zstep. zstep. zstep. zstep. zstep. bf. zstep. rewrite (sx32_wz (is_wbits s)) by lia. zstep. br_true.
  (* lb a1,0(a5) ; bnez ; li a1,0 ; lui a2,4 ; add a2,a2,-193 ; ld a3,64(s1) ; sw a2,0(a3) (mode := TYPE) *)
  zstep. zstep. bf. zstep. zstep. zstep. zstep. lstep.
  rewrite (land_m5 (is_wrap s)) in GA by lia.
  apply evt_done. eexists. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [unfold zs_pub, irg_priv0; cbn [app]; unfold ZA_ZCALLOC, ZA_ZCFREE; exact CELLS|].
  split; [exact ZS|].
  split; [unfold isA_cells, isy_rst_st; exact GA|].
  do 17 eexists. zreg_eq.
Qed.

End ISYR.
