(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ITree Nodes Decode SysStep ImageA RzCPS NodesA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio Canon ZHarnessF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_small R_m2s I_consts I_qck RT_iface D_iface D_defs D_kit D_clx FX_Stdio_iface F_towrite F_fwrite. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import X_bridge X_bridge2. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import I_readw2 I_read I_fwritew I_iodefs X_open I_fwrite N_zfw Zf_needs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* I_qck.chk_ok_agree over the shadow window only (the sources here are below 2^47, so their shadow is too) *)
Lemma zfw_chk_agree : forall m m' p n, chk_ok m p n -> 0 <= p -> p + n <= 2^47 ->
  agree_on (fun x => 0x7fff8000 <= x < 0x10007fff8000) m m' -> chk_ok m' p n.
Proof.
  intros m m' p n (AC & QW & RO) H0 H1 AG. split; [| split; [| exact RO]].
  - intros i Hi. destruct (AC i Hi) as (b & Hb & Ok). exists b. split; [| exact Ok].
    apply (bytes_at_agree bsegs m m' _ _ Hb). apply (agree_sub _ _ _ _ AG). intros x Hx. cbn [length] in Hx.
    unfold shad, SHB in Hx. Z.div_mod_to_equations. lia.
  - intros Hn. destruct (QW Hn) as (w1 & w2 & W1 & W2). exists w1, w2. split.
    + apply (ro_cells_agree bsegs m m' _ _ W1). apply (agree_sub _ _ _ _ AG). intros x Hx. cbn [cells_size csize] in Hx.
      unfold al8, shad, SHB in Hx. Z.div_mod_to_equations. lia.
    + apply (ro_cells_agree bsegs m m' _ _ W2). apply (agree_sub _ _ _ _ AG). intros x Hx. cbn [cells_size csize] in Hx.
      unfold al8, shad, SHB in Hx. Z.div_mod_to_equations. lia.
Qed.

Lemma zfw_img_bytes : forall m a l, mem_inv bsegs m -> 0 <= a -> a + Z.of_nat (length l) <= 2^64 ->
  ro_bytes_b bsegs a (map (Z_to_bv 8) l) = true -> bytes_at bsegs m a (map (Z_to_bv 8) l).
Proof.
  intros m a l MI H0 H1 HB. apply ro_bytes_at; [exact MI | lia | rewrite length_map; lia|].
  apply ro_bytes_b_sound. exact HB.
Qed.

Section XFwriteC.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AF_ICPT : forall Σ m, ART RT Σ m -> icpt_consts m.
Hypothesis RIP : rip_stmt.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, STDERR_FILE in *; lia.

Theorem fwrite_chk_ok : forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (sa : Z) (s : list byte) (lo : Z),
  a0 = Z_to_bv 64 sa -> a1 = Z_to_bv 64 (Z.of_nat (length s)) -> a2 = Z_to_bv 64 1 -> a3 = Z_to_bv 64 STDERR_FILE ->
  0 < Z.of_nat (length s) <= 64 -> 0x10000 <= sa -> sa + Z.of_nat (length s) <= STDERR_FILE ->
  bytes_at bsegs m sa s -> chk_ok m sa (Z.of_nat (length s)) ->
  fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  ERR_repA m -> io_ssp m ->
  ART RT Σ m -> mem_inv bsegs m -> call_ok RT Σ m sp lo ->
  cpsE bsegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                     s10 s11 t3 t4 t5 t6 F fc e_fwrite m)))
    (evw 2 (map bv_unsigned s))
    (ASTA RT Σ (PMfd F0 fs0)
       (fun ms => exists v m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
          /\ rt_after RT Σ (bv_unsigned sp) lo m m' /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) IO_FPA m m'
          /\ ERR_repA m' /\ (forall so, OUT_repA so m -> OUT_repA so m'))).
Proof using AF AF_ICPT RIP.
  intros Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m sa s lo
    Ha0 Ha1 Ha2 Ha3 Hlen SA1 SA2 HB CHK HFD ERR0 (g & SG1 & SG2) ART0 MI0 CALL.
  subst a0 a1 a2 a3.
  intros T c Hc Hk.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct CALL as (ST & LOW & LOR & SPT & SPA).
  set (usp := bv_unsigned sp) in *.
  pose proof (bv_unsigned_in_range 64 sp) as USR. unfold bv_modulus in USR. change (bv_unsigned sp) with usp in USR.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  rewrite ESP in Hc.
  destruct (AF_ICPT Σ m ART0) as (AI & RR & M2S & ACCP & RF & ACC1 & ACC2).
  assert (LO0 : 0x7fff7f800000 <= lo) by ul.
  set (len := Z.of_nat (length s)) in *.
  set (s' := map bv_unsigned s).
  assert (LS' : zlength s' = len) by (unfold zlength, s'; rewrite length_map; reflexivity).
  assert (SAR : 0x10000 <= sa /\ sa + len <= 0xc2ba8) by (unfold STDERR_FILE in SA2; lia).

  set (Qfin := fun (x : unit * unit) (ms' : machine_state) => exists (m3 : mem),
         (exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
            ms' = MS (mkR ra (Z_to_bv 64 usp) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7'
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m3 (seg_rom bsegs))
         /\ munch [(lo, usp); (0xc2ba8, 0xc2c90)] m m3 /\ wmono bsegs m m3 /\ mem_inv bsegs m3 /\ stk bsegs m3 lo usp
         /\ stderr_wfile0 m3).
  assert (IMPL : impl bsegs (at_node bsegs) ((stderr_fwrite s' : @M unit unit) tt) (epost Qfin)
                   (entry_st ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 sa) (Z_to_bv 64 len) (Z_to_bv 64 1)
                      (Z_to_bv 64 STDERR_FILE) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fwrite m)).
  { eapply impl_evt;
      [exact (fwrite_walkA usp sa len STDERR_FILE ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m lo ST LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) ltac:(ul) RF AI MI0)|].
    intros ms1 (m1 & junk & -> & MU1 & WM1 & MI1 & FRb & FRt & ST1).
    assert (AG1 : agree_on (fun x => x < usp - 2144) m m1).
    { apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn. split; [lia| exact I]. }
    assert (ERR1 : stderr_wfile0 m1).
    { apply (stderr_wfile0_agree m m1); [| exact WM1| exact ERR0]. apply (agree_sub _ _ _ _ AG1). intros x Hx. ul. }
    assert (HB1 : bytes_at bsegs m1 (bv_unsigned (Z_to_bv 64 sa)) (map (fun z => Z_to_bv 8 z) s')).
    { rewrite unsigned_lit by lia. unfold s'. rewrite map_to_bytes_unsigned.
      apply (bytes_at_agree bsegs m m1 _ _ HB). apply (agree_sub _ _ _ _ AG1). intros x Hx. fold len in Hx. ul. }
    assert (SSP1 : ssp_cells m1 g).
    { split.
      - apply (ro_cells_agree bsegs m m1 _ _ SG1). apply (agree_sub _ _ _ _ AG1). intros x Hx. cbn in Hx. ul.
      - apply (ro_cells_agree bsegs m m1 _ _ SG2). apply (agree_sub _ _ _ _ AG1). intros x Hx. cbn in Hx. ul. }
    assert (EU1 : bv_unsigned (Z_to_bv 64 (usp + -2128)) = usp + -2128) by (apply unsigned_lit; ul).
    pose proof (@fwrite_diag_proof unit towrite_proof (Z_to_bv 64 0x48144) (Z_to_bv 64 (usp + -2128)) gp tp t0 t1 t2
                  (Z_to_bv 64 usp) (Z_to_bv 64 len) (Z_to_bv 64 sa) (Z_to_bv 64 len) (Z_to_bv 64 1) (Z_to_bv 64 STDERR_FILE)
                  (Z_to_bv 64 0xb3cc0) a5 a6 a7 (Z_to_bv 64 sa) (Z_to_bv 64 STDERR_FILE) (Z_to_bv 64 1) (Z_to_bv 64 1)
                  s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 tt lo g s' ERR1 HB1 (Forall_unsigned_byte s) ltac:(rewrite LS'; lia)
                  ltac:(rewrite LS'; reflexivity) eq_refl eq_refl ltac:(rewrite EU1; exact ST1) ltac:(rewrite EU1; unfold FWRITE_DEPTH; ul)
                  ltac:(unfold GLOBALS_TOP; ul) ltac:(rewrite unsigned_lit by lia; rewrite LS'; left; ul)
                  ltac:(rewrite unsigned_lit by lia; rewrite LS'; left; ul) SSP1 MI1) as IM.
    unfold implM in IM.
    eapply impl_post_evt''; [exact IM|].
    intros [|[xr st']] ms2 H2; [apply evt_done; exact I|].
    cbn [epost fst snd] in H2 |- *.
    destruct H2 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2
                    & ST2 & ERR2 & SSP2 & _).
    rewrite EU1 in MU2, ST2.
    rewrite (ret_pc_even 0x48144) by lia.
    assert (AG2 : agree_on (fun x => usp - 2128 <= x \/ ((0xbe5f0 <= x < 0xbe610) \/ (0xc7638 <= x < 0xc7640) \/ (0xc8320 <= x < 0xc8338)) \/ (SHB <= x < 0x10007fff8000)) m1 m2).
    { apply (agree_of_munch _ _ _ _ MU2). intros x Hx. cbn. unfold SHB in Hx. split; [lia|]. split; [ul| exact I]. }
    pose proof (rw_cells_agree bsegs m1 m2 _ _ FRb ltac:(apply (agree_sub _ _ _ _ AG2); intros x Hx; cbn in Hx; left; lia) WM2) as FRb2.
    pose proof (rw_cells_agree bsegs m1 m2 _ _ FRt ltac:(apply (agree_sub _ _ _ _ AG2); intros x Hx; cbn in Hx; left; lia) WM2) as FRt2.
    assert (AG12 : agree_on (fun x => ((0xbe5f0 <= x < 0xbe610) \/ (0xc7638 <= x < 0xc7640) \/ (0xc8320 <= x < 0xc8338)) \/ (SHB <= x < 0x10007fff8000)) m m2).
    { apply (agree_trans _ m m1 m2); [apply (agree_sub _ _ _ _ AG1); intros x Hx; unfold SHB in Hx; ul|].
      apply (agree_sub _ _ _ _ AG2). intros x Hx. right. exact Hx. }
    assert (M2S2 : m2s_cells m2).
    { destruct M2S as (G1 & G2 & G3). split; [| split].
      - apply (rw_cells_agree bsegs m m2 _ _ G1); [| exact (wmono_trans bsegs m m1 m2 WM1 WM2)].
        apply (agree_sub _ _ _ _ AG12). intros x Hx. cbn in Hx. lia.
      - apply (rw_cells_agree bsegs m m2 _ _ G2); [| exact (wmono_trans bsegs m m1 m2 WM1 WM2)].
        apply (agree_sub _ _ _ _ AG12). intros x Hx. cbn in Hx. lia.
      - apply (rw_cells_agree bsegs m m2 _ _ G3); [| exact (wmono_trans bsegs m m1 m2 WM1 WM2)].
        apply (agree_sub _ _ _ _ AG12). intros x Hx. cbn in Hx. lia. }
    assert (CHK2 : chk_ok m2 sa len).
    { apply (zfw_chk_agree m m2 sa len CHK); [lia| ul|]. apply (agree_sub _ _ _ _ AG12). intros x Hx. right. unfold SHB. lia. }
    eapply evt_mono.
    { apply (fwrite_walkC RIP usp sa len STDERR_FILE ra gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3' t4' t5' t6' F fc m2 lo junk ST2 LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(ul) ltac:(lia) ltac:(ul)
               CHK2 M2S2 FRb2 FRt2 MI2). }
    intros ms3 (m3 & RS3 & MU3 & WM3 & MI3 & ST3).
    exists m3. split; [exact RS3|].
    split.
    { apply (munch_merge [(lo, usp); (0xc2ba8, 0xc2ba8 + 232)] [(usp - 2208, usp - 2128)] _ m m2 m3).
      - apply (munch_merge [(usp - 2144, usp)] [(lo, usp + -2128); (0xc2ba8, 0xc2ba8 + 232)] _ m m1 m2 MU1 MU2).
        intros x Hx. cbn in Hx |- *. unfold RT_STACK in *. intuition lia.
      - exact MU3.
      - intros x Hx. cbn in Hx |- *. unfold RT_STACK in *. intuition lia. }
    split; [exact (wmono_trans bsegs m m2 m3 (wmono_trans bsegs m m1 m2 WM1 WM2) WM3)|]. split; [exact MI3|].
    split; [exact ST3|].
    apply (stderr_wfile0_agree m2 m3); [| exact WM3| exact ERR2].
    apply (agree_of_munch _ _ _ _ MU3). intros x Hx. cbn. split; [ul| exact I]. }

  assert (TOK : tok [2] ((stderr_fwrite s' : @M unit unit) tt)).
  { unfold stderr_fwrite. rewrite LS'. replace (0 <? len) with true by (symmetry; apply Z.ltb_lt; lia).
    unfold stdio_writev. apply tok_wv_loop; [left; reflexivity| cbn; lia| |];
      unfold WV_FUEL, iov_start, iov_total; cbn [concat]; rewrite app_nil_r; rewrite LS'; lia. }
  assert (RZ : rz bsegs c (TT ((stderr_fwrite s' : @M unit unit) tt) (fun _ => t_emit [] T))).
  { apply (impl_realizes bsegs SEGTOP_A asegs_wx asegs_below [2] _ (rt_allow RT Σ) (fun mo => ARTM RT Σ mo /\ PMfd F0 fs0 mo) Qfin
             (fun _ => t_emit [] T)
             (entry_st ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 sa) (Z_to_bv 64 len) (Z_to_bv 64 1)
                (Z_to_bv 64 STDERR_FILE) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fwrite m) c
             (ASTA_PM_mat_stable RT AF Σ F0 fs0)); [| exact TOK| exact Hc| exact IMPL|].
    - intros mo fd (HAR & HF & _) Hin. cbn in Hin. destruct Hin as [<-|[]]. rewrite HF. exact HFD.
    - intros x ms' c' HQ Hc'.
      assert (R : rz bsegs c' T).
      { apply Hk. eapply ASTA_conseq; [exact Hc'|]. intros ms <-.
        destruct HQ as (m3 & (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->) & MU3 & WM3 & MI3
                        & ST3 & ERR3).
        exists (Z_to_bv 64 1), m3. split.
        { rewrite ESP. do 16 eexists. reflexivity. }
        split; [split; [| split; [exact MI3| split; [exact WM3| exact ST3]]]|].
        - apply (af_frame RT AF Σ m m3 lo ART0); [ul| | exact WM3].
          intros a Ha. apply MU3. cbn. split; [intros Hin; apply Ha; left; ul|]. split; [| exact I].
          intros Hin. apply Ha. right; left. apply client_static_intro. lia.
        - split; [| split; [exact ERR3|]].
          + intros a Ha Hout. apply MU3. cbn in Hout |- *. destruct Hout as (O1 & O2 & O3 & _). split; [| split; [exact O1| exact I]].
            destruct (aclient_split RT AF Σ m usp _ ART0 Ha); ul.
          + intros so0 OUT. apply (stdout_file_agree so0 m m3); [| exact WM3| exact OUT].
            apply (agree_of_munch _ _ _ _ MU3). intros y Hy. cbn. split; [ul| split; [lia| exact I]]. }
      eapply rz_conseq'; [exact R|]. apply t_eq_sym, t_emit_nil_eq. exact (rz_nonempty bsegs _ _ R). }
  eapply rz_conseq'; [exact RZ|].
  unfold stderr_fwrite. rewrite LS'. replace (0 <? len) with true by (symmetry; apply Z.ltb_lt; lia).
  unfold stdio_writev.
  eapply t_eq_trans.
  { apply (TT_wv_loop (WV_FUEL (iov_start [] s')) 2 (iov_start [] s') tt (fun _ => t_emit [] T)); [cbn; lia| | | apply t_emit_has_nil];
      unfold WV_FUEL, iov_start, iov_total; cbn [concat]; rewrite app_nil_r; rewrite LS'; lia. }
  cbn [iov_start concat]. rewrite app_nil_r. rewrite <- evw_to_bytes.
  eapply t_eq_trans; [apply t_eq_sym, t_emit_app|]. rewrite app_nil_r. apply t_eq_refl.
Qed.

Hypothesis AF_SHW : forall Σ m p n, ART RT Σ m -> 0 < n -> rng_class RT Σ p n -> qc_words m p n /\ region_in_mem p n.

Lemma zf_should_bytes : Z.of_nat (length (map (Z_to_bv 8) MSGF_SHOULD)) = 49.
Proof. rewrite length_map. vm_compute. reflexivity. Qed.

Lemma zf_should_unsigned : map bv_unsigned (map (Z_to_bv 8) MSGF_SHOULD) = MSGF_SHOULD.
Proof. vm_compute. reflexivity. Qed.

Lemma zf_should_img : ro_bytes_b bsegs ZHF_LIT_SHOULD (map (Z_to_bv 8) MSGF_SHOULD) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem fwrite_zhf_ok : fwrite_zhf_icontract RT OUT_repA ERR_repA IO_FPA.
Proof using AF AF_ICPT RIP AF_SHW.
  intros Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m la len msg lo
    Ha0 Ha1 Ha2 Ha3 HIN HFD ERR0 SSP ART0 MI0 CALL.
  unfold zhf_fwrites in HIN. destruct HIN as [E|[]]. injection E as <- <- <-.
  assert (CHK : chk_ok m ZHF_LIT_SHOULD 49).
  { pose proof (af_acc_lits RT AF Σ m ART0) as AL. rewrite Forall_forall in AL.
    assert (HL : In (0x21080, 50) ACC_LITS) by (unfold ACC_LITS; repeat (first [left; reflexivity | right])).
    pose proof (AL _ HL) as AC50. cbn [fst snd] in AC50.
    destruct (AF_SHW Σ m ZHF_LIT_SHOULD 49 ART0 ltac:(lia) ltac:(right; right; right; unfold ZHF_LIT_SHOULD, SEGTOP_A; lia))
      as (QW & RIM).
    split; [| split; [exact QW|]].
    - exact (acc_sub bsegs m _ _ ZHF_LIT_SHOULD 49 AC50 ltac:(unfold ZHF_LIT_SHOULD; lia) ltac:(unfold ZHF_LIT_SHOULD; lia)).
    - intros _. split; [exact RIM| lia]. }
  rewrite <- zf_should_unsigned.
  apply (fwrite_chk_ok Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
           ZHF_LIT_SHOULD (map (Z_to_bv 8) MSGF_SHOULD) lo).
  - exact Ha0.
  - rewrite zf_should_bytes. exact Ha1.
  - exact Ha2.
  - exact Ha3.
  - rewrite zf_should_bytes. lia.
  - unfold ZHF_LIT_SHOULD. lia.
  - rewrite zf_should_bytes. unfold ZHF_LIT_SHOULD, STDERR_FILE. lia.
  - pose proof zf_should_bytes as ZB. rewrite length_map in ZB.
    apply zfw_img_bytes; [exact MI0| unfold ZHF_LIT_SHOULD; lia| rewrite ZB; unfold ZHF_LIT_SHOULD; lia|].
    exact zf_should_img.
  - rewrite zf_should_bytes. exact CHK.
  - exact HFD.
  - exact ERR0.
  - exact SSP.
  - exact ART0.
  - exact MI0.
  - exact CALL.
Qed.

End XFwriteC.
