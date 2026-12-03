(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateSync RefInflateSafeD RefInflateSafeS2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Zg_isync_pureA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_dimgA Z_iimgA Zg_isync_defsA Zg_iresetGA Zg_isync_rstA Zg_isync_epiA Zg_isync_headA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** the write set of the reset call and the restores: inflateReset's frame and this one, the stream, the state's
    head and tail *)
Definition isy_rstcWB (L : ilay) (lo usp : Z) : list (Z * Z) :=
  [(lo, usp); (il_S L, il_S L + 112); (il_As L, il_As L + 168); (il_As L + 7160, il_As L + 7168)].

Lemma isy_rstcB : forall (usp lo : Z) (L : ilay) (s : inflate_state) (ni ai ti no ao to tin fl msg adler : Z) (p1 p2 p3 pad jp hb : list byte) (dt resv : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (gp tp y5 y6 y7 x8 y11 y12 y13 y14 y15 y16 y17 x22 y28 y29 y30 y31 : word) F fc (m : mem),
  let S := il_S L in let As := il_As L in
  ilay_okA haII L s ->
  HEAD <= is_mode s <= SYNC -> is_wbits s = is_reqbits s -> 0 < is_reqbits s < 2^31 -> 0 <= is_reqwrap s < 2^31 ->
  0 <= fl < 2^31 ->
  stk bsegs m lo (usp + -144) -> lo + 144 <= usp + -144 -> 0x7fff7f800000 <= lo -> usp + 16 <= 2^47 ->
  As + 7176 <= lo -> (usp <= S \/ S + 112 <= lo) ->
  (As + 7176 <= shad As \/ shad As + 897 <= As) -> (S + 112 <= shad As \/ shad As + 897 <= S) ->
  isy_shb_cells m -> mem_inv bsegs m ->
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv) -> zsh bsegs m S 14 ->
  rw_cells bsegs m As (isA_cells haII L s) -> rw_cells bsegs m (As + 7160) (isT_cells s pad) -> zsh bsegs m As 897 ->
  rw_cells bsegs m (usp + -144) (isy_slots4r L ++ CB 4 jp :: CB 4 hb :: isy_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  evt bsegs (fun ms => exists (m' : mem),
      munch (isy_rstcWB L lo usp) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ stk bsegs m' lo usp
      /\ rw_cells bsegs m' S (zs_pub ni ai tin no ao to p1 p2
                               ++ irgb_priv0 L (if is_reqwrap s =? 0 then adler else Z.land (is_reqwrap s) 1) p3 resv)
      /\ zsh bsegs m' S 14 /\ zsh bsegs m' As 897
      /\ rw_cells bsegs m' As (isA_cells haII L (isy_rst_st (irg_keep (irg_s1 s)) fl))
      /\ rw_cells bsegs m' (As + 7160) (isT_cells (irg_keep (irg_s1 s)) pad)
      /\ exists z5 z6 z7 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word,
         ms = MS (mkR ra (wz usp) gp tp z5 z6 z7 s0 s1 (wz 0) (wz 0) z12 z13 z14 z15 z16 z17
                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 z28 z29 z30 z31)
                 F (ret_pc ra) fc None m' (seg_rom bsegs))
    (MS (mkR (wz ISY_RST_RA) (wz (usp + -144)) gp tp y5 y6 y7 x8 (wz (Z.shiftr (S + 40) 3 + SHB)) (wz S) y11 y12 y13 y14 y15 y16 y17
             (wz (S + 16)) (wz S) (wz (S + 40)) (wz SHB) x22 (wz to) (wz fl) (wz (Z.shiftr (S + 16) 3 + SHB)) (wz tin)
             (wz (Z.shiftr (As + 28) 3 + SHB)) y28 y29 y30 y31)
        F (wz ISY_IRESET) fc None m (seg_rom bsegs)).
Proof.
  intros until m. cbv zeta. intros LAY MR WB RBR RWR FLR ST LOSP LOS SPH AsLO SSP SAA SAS CC MI CELLS ZS GA GT ZA FRA.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof LAY as (_ & _ & AP & _). unfold apart in AP.
  assert (EUB : bv_unsigned (wz (usp + -144)) = usp + -144) by (apply unsigned_lit; lia).
  (* inflateReset *)
  pose proof (iresetG_wB lo L s ni ai ti no ao to msg adler p1 p2 p3 pad dt resv
                (wz ISY_RST_RA) (wz (usp + -144)) gp tp y5 y6 y7 x8 (wz (Z.shiftr (il_S L + 40) 3 + SHB)) y11 y12 y13 y14 y15 y16 y17
                (wz (il_S L + 16)) (wz (il_S L)) (wz (il_S L + 40)) (wz SHB) x22 (wz to) (wz fl) (wz (Z.shiftr (il_S L + 16) 3 + SHB)) (wz tin)
                (wz (Z.shiftr (il_As L + 28) 3 + SHB)) y28 y29 y30 y31 F fc m) as HR.
  cbv zeta in HR. rewrite EUB in HR.
  rewrite (ret_pc_even ISY_RST_RA) in HR by (unfold ISY_RST_RA; first [lia | reflexivity]).
  eapply evt_cut;
    [ apply HR; [exact LAY | exact MR | exact WB | lia | exact RWR | exact ST | lia | exact LOS | lia | exact CC | exact MI | lia | lia
                | exact SAA | exact SAS | exact CELLS | exact ZS | exact GA | exact GT | exact ZA] |].
  clear HR.
  intros ms1 (m1 & v5 & v6 & v7 & v11 & v12 & v13 & v14 & v15 & v16 & v17 & v28 & v29 & v30 & v31 & -> & MU1 & WM1 & MI1 & ST1
              & CELLS1 & ZS1 & ZA1 & GA1 & GT1).
  unfold irgb_W in MU1.
  assert (FRA1 : rw_cells bsegs m1 (usp + -144) (isy_slots4r L ++ CB 4 jp :: CB 4 hb :: isy_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { eapply (rw_cells_transport bsegs _ m m1); [exact FRA| exact MU1| exact WM1|].
    unfold isy_slots4r, isy_saved. cbn [app cells_size csize Nat.add disjoint_from]. lia. }
  destruct (proj1 (rw_cells_app m1 (usp + -144) (isy_slots4r L) (CB 4 jp :: CB 4 hb :: isy_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) FRA1)
    as [SL1 _].
  assert (LAY1 : ilay_okA haII L (irg_keep (irg_s1 s))) by (unfold ilay_okA in *; exact LAY).
  (* the restores after the reset *)
  pose proof (isy_wRB (usp + -144) L (irg_keep (irg_s1 s)) ni ai 0 no ao 0 tin to fl
                (if is_reqwrap s =? 0 then adler else Z.land (is_reqwrap s) 1) p1 p2 p3 resv
                (wz ISY_RST_RA) gp tp v5 v6 v7 x8 (wz 0) v11 v12 v13 v14 v15 v16 v17 x22 v28 v29 v30 v31 F fc m1) as HB.
  cbv zeta in HB.
  eapply evt_cut;
    [ apply HB; [exact LAY1 | exact FLR | exact RWR | change (0 < is_wbits s < 2^31); lia | lia | lia | lia | lia
                | exact SAA | exact SAS | exact MI1 | exact CELLS1 | exact ZS1 | exact GA1 | exact ZA1 | exact SL1] |].
  clear HB.
  intros ms2 (m2 & MU2 & WM2 & MI2 & CELLS2 & ZS2 & ZA2 & GA2 & SL2 & w9 & w10 & w12 & w13 & w15 & w18 & w20 & w24 & ->).
  unfold isy_rstWB in MU2.
  assert (FRA2 : rw_cells bsegs m2 (usp + -144) (isy_slots4r L ++ CB 4 jp :: CB 4 hb :: isy_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { eapply (rw_cells_transport bsegs _ m1 m2); [exact FRA1| exact MU2| exact WM2|].
    unfold isy_slots4r, isy_saved. cbn [app cells_size csize Nat.add disjoint_from]. lia. }
  assert (GT2 : rw_cells bsegs m2 (il_As L + 7160) (isT_cells (irg_keep (irg_s1 s)) pad)).
  { eapply (rw_cells_transport bsegs _ m1 m2); [exact GT1| exact MU2| exact WM2|].
    unfold isT_cells. cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (ST2 : stk bsegs m2 lo (usp + -144)).
  { eapply (stk_transport_disjoint bsegs _ m1 m2); [exact ST1 | exact MU2 | exact WM2 |]. cbn [disjoint_from]. lia. }
  destruct (isy_frame_low m2 (usp + -144)
              [C8 (wz (il_As L + 28)); C8 (wz (Z.shiftr (il_As L + 8) 3 + SHB)); C8 (wz (il_As L)); C8 (wz (il_As L + 8)); CB 4 jp; CB 4 hb]
              (isy_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) FRA2 eq_refl) as (j & FR').
  assert (LO2 : lo <= usp - 144) by lia.
  assert (SPH2 : usp < 2^63) by lia.
  (* the exit *)
  eapply evt_mono;
    [ exact (isy_wX usp lo 0 j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ gp tp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    F fc m2 ST2 LO2 LOS SPH2 MI2 FR') |].
  intros ms3 (-> & ST3). exists m2.
  split.
  { unfold isy_rstcWB. intros a Ha. cbn [outside] in Ha. destruct Ha as (O1 & O2 & O3 & O4 & _).
    rewrite (MU2 a), (MU1 a); [reflexivity| cbn [outside]; repeat split; lia..]. }
  split; [exact (wmono_trans bsegs m m1 m2 WM1 WM2)|]. split; [exact MI2|]. split; [exact ST3|].
  split; [exact CELLS2|]. split; [exact ZS2|]. split; [exact ZA2|]. split; [exact GA2|]. split; [exact GT2|].
  do 13 eexists. reflexivity.
Qed.
