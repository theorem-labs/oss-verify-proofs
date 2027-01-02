(** * GzR.PReadG — gz_read's contract on a GZP of any content at zlib 1.4, plain image
(* reloc_lits: moved to the unpatched link (             ) *)
      (             S6, 2026-11-12: the 1.4 text.  Base:        's 1.4 walk of the non-G family, GzR/PRead.v of
      2026-11-07 (its paths: the exit, memcpy's copy, the fetch call, the skip loop, the entry), re-fitted to the G
      family on the kit [GzR.PReadGK]; the direct arms follow        's 1.3.1 text of this file on       's 1.4
      segments [GzR.RReadGS].)

    [GzR.PReadGS.gz_read_stmtG14] (= [GzReadContractsGNr.gz_read_stmtGN] word for word) on minigzip's image, from
    the segments of [GzR.RRead] and [GzR.RReadG], memcpy's machine contract ([P.F_memcpy.memcpy_spec]), gz_fetch's
    contract ([PFetchGS.gz_fetch_stmtG14]), gz_decomp's ([PDecompGS.gz_decomp_half14] at user = true), gz_error's
    ([GzContracts.gz_error_stmt]), the direct COPY arm ([GzR.PReadGK.copy_arm_stmt], proved in GzR/PReadGC), and
    the kit's two classes ([RCtx]: the context; [RRun]: gz_read's entry state and the caller's buffer). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws
  GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzKeep GzHead14 GzErrno14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import F_memcpy.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContracts GzRFrame RLook RDecomp14 RFetch RRead PAvail PFetch
  GzReadCalls GzReadContractsG GzReadCallsG RAvail RAvailG RReadGS RReadG PAvailGL PAvailG GzReadContractsGN
  GzReadContractsGNr PFetchGM PFetchGR PFetchGS PReadGS PReadGK.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require PDecompGS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzComp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require GzContractsRs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(* ------------------------------------------------------------------------- *)
(* gz_read's paths                                                           *)
(* ------------------------------------------------------------------------- *)

Section Paths.
Context {St ptr DS IS Cl : Type} {X : @RCtx St ptr DS IS Cl} {R : @RRun St ptr DS IS Cl X}.
Local Notation G := (gzst ptr DS IS).
Local Notation gzh := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation ra := r_ra. Local Notation sp := r_sp. Local Notation gp := r_gp. Local Notation tp := r_tp.
Local Notation s0 := r_s0. Local Notation s1 := r_s1. Local Notation s2 := r_s2. Local Notation s3 := r_s3.
Local Notation s4 := r_s4. Local Notation s5 := r_s5. Local Notation s6 := r_s6. Local Notation s7 := r_s7.
Local Notation s8 := r_s8. Local Notation s9 := r_s9. Local Notation s10 := r_s10. Local Notation s11 := r_s11.
Local Notation c := r_c. Local Notation lo := r_lo. Local Notation sE := r_sE. Local Notation mE := r_mE.
Local Notation g0 := r_g0. Local Notation A := r_A. Local Notation Bf := r_Bf. Local Notation len0 := r_len0.

Local Notation Q := (gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo
                       [(Bf, Bf + len0)] [] (fun r : G * list Z => own (Some (fst r)))
                       (fun r s' m' a0' => a0' = wz (zlen (snd r))
                          /\ rd_afterG psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file A
                               (Some (fst r)) s' m'
                          /\ bytes_at psegs m' Bf (gz_bytes (snd r))
                          /\ g_mode (fst r) = GZ_READ /\ gz_used (fst r) <= gz_used g0 + len0 /\ zlen (snd r) <= len0
                          /\ rd_arrG psegs m' Bf len0 /\ g_fd (fst r) = g_fd g0
                          /\ x_pos (g_x g0) <= x_pos (g_x (fst r)))).

(** The direct COPY arm (GzR/PReadGC proves [PReadGK.copy_arm_stmt]; the theorem below gives it). *)
Hypothesis COPYARM : copy_arm_spec.

(** Head stores, and stores to the z_stream's next_out / avail_out, are inside the state block's first 184 bytes. *)
Lemma pr_munch_136 : forall (m m' : mem), munch [(A, A + 136)] m m' -> munch [(A, A + 184)] m m'.
Proof. intros m m' MU. apply (pr_munch_A m m' A (A + 136)); [lia| lia| exact MU]. Qed.

Lemma pr_munch_zs : forall (m m' : mem), munch [(A + 136, A + 184)] m m' -> munch [(A, A + 184)] m m'.
Proof. intros m m' MU. apply (pr_munch_A m m' (A + 136) (A + 184)); [lia| lia| exact MU]. Qed.

(** gz_read's return (after a head write or none): the contract's post. *)
Lemma pr_exit : forall st m m' g g' got (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pr_inv st m g -> munch [(A, A + 184)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  gzh st m' A (Some g') -> gz_erG (Some g') -> rd_okG rd_file (Some g') st -> own (Some g') = own (Some g) ->
  bytes_at psegs m' Bf (gz_bytes got) -> g_mode g' = GZ_READ -> gz_used g' <= gz_used g0 + len0 ->
  zlen got <= len0 -> rd_arrG psegs m' Bf len0 -> g_fd g' = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g') -> frm0 fc ->
  Q (g', got) st (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (zlen got)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                          t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegs)).
Proof. rhyps.
  intros st m m' g g' got t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hinv MU WM MI Hgf' Her' Hrok' Eo Hb Hm' Hused
    Hgl Hall Hfd' Hp' Hfc.
  pose proof (pr_env_sp st m g Hinv) as Hsp. destruct Hinv as (_ & Hfr & _ & Hgf & _). laws.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ sp tp lo Hsp (pr_munch_head m m' g Hfile MU _) WM MI) as [Henv1 Hfr1].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [cbn [fst]; rewrite Eo; exact Henv1|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp sp [] [(Bf, Bf + len0)] Hfr1 (Z.le_refl _)
                                                  (fun x _ => I)))|].
  split; [apply keeps_nil|].
  cbn [fst snd]. split; [reflexivity|].
  split; [|split; [exact Hb| split; [exact Hm'| split; [exact Hused| split; [exact Hgl| split; [exact Hall| split; [exact Hfd'| exact Hp']]]]]]].
  unfold rd_afterG. exact (conj Hgf' (conj Her' Hrok')).
Qed.

(** Bytes in [out]: memcpy copies [k = min(len, have)] of them to the caller's buffer. *)
Lemma pr_cpy : forall (P : machine_state -> Prop) (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pr_inv st m g -> x_have (g_x g) <> 0 -> zlen acc < len0 ->
  u8arr psegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc ->
  u8arr psegs m (Bf + zlen acc) rest ->
  (forall (m1 : mem) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
     pr_inv st m1 g ->
     u8arr psegs m1 Bf
       (gz_bytes (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (len0 - zlen acc) (x_have (g_x g))))) ->
     u8arr psegs m1 (Bf + zlen acc + Z.min (len0 - zlen acc) (x_have (g_x g)))
       (skipn (Z.to_nat (Z.min (len0 - zlen acc) (x_have (g_x g)))) rest) ->
     P (MS (mkR (wz PC_GRD_MCPY) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (len0 - zlen acc))
                a0 a1 a2 a3 a4 a5 a6 a7 (wz (Bf + zlen acc)) (wz (zlen acc))
                (wz (Z.min (len0 - zlen acc) (x_have (g_x g)))) (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                (wz (Z.min (len0 - zlen acc) (x_have (g_x g)))) (wz (len0 - zlen acc)) x27 t3 t4 t5 t6)
           F (wz PC_GRD_MCPY) fc None m1 (seg_rom psegs))) ->
  evt psegs P
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (len0 - zlen acc)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (Bf + zlen acc)) (wz (zlen acc)) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom psegs)).
Proof. rhyps.
  intros P g st m acc rest ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 F fc Hinv Hh Hacc Hb Hrl Hu K.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pr_stk st m g Hinv) as [STK MI].
  pose proof (pr_sep st m g Hinv) as Hsep.
  pose proof Hgf as Hgf0.
  destruct (pr_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA63 & Hsrcg & Esk & L16).
  pose proof (pr_er_have g Her Hm Hh) as [Hn0 Hhv].
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & _ & _ & Ok6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                      Ok23 & _).
  assert (Hol : out_live g) by (split; [lia| left; exact Hm]).
  pose proof Hfields as (_ & Fout & Fnxt & _).
  destruct (Fout Hol) as (po & Eout & Eoutp).
  pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
  pose proof Hmem as (_ & Hmout & _).
  pose proof (Hmout Hol) as Hob.
  pose proof (Ok23 Hol) as Hlo_out. rewrite Hm, Z.eqb_refl in Hlo_out.
  assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
  { change (In (addr po, addr po + zlen (b_data (g_out g)))
               ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
    right. apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Eout]. }
  rewrite Forall_forall in Hsep, Hrng.
  pose proof (Hsep _ Hpo) as Dpo. pose proof (Hrng _ Hpo) as Rpo. cbn [fst snd] in Dpo, Rpo.
  set (k := Z.min (len0 - zlen acc) (x_have (g_x g))) in *.
  assert (Ek : k = Z.min (len0 - zlen acc) (x_have (g_x g))) by reflexivity.
  destruct (pr_u8arr_split m (Bf + zlen acc) rest k Hu ltac:(lia)) as [Hdst Hrest].
  assert (Hsrc : bytes_at psegs m nxt (gz_bytes (lsub (b_data (g_out g)) (x_next (g_x g)) k))).
  { rewrite Enxt. unfold lsub, gz_bytes. rewrite <- firstn_map, <- skipn_map.
    apply pr_bytes_sub; [exact (proj1 Hob)| lia| lia|]. rewrite length_map. unfold zlen in Hlo_out. lia. }
  assert (Hsl : length (gz_bytes (lsub (b_data (g_out g)) (x_next (g_x g)) k)) = Z.to_nat k).
  { unfold gz_bytes, lsub. rewrite length_map, length_firstn, length_skipn. unfold zlen in Hlo_out. lia. }
  (* memcpy(buf, next, k) *)
  eapply evt_cut.
  { eapply grm_to_memcpy with (A := A) (have := x_have (g_x g)) (nxt := nxt) (got := zlen acc)
      (len := len0 - zlen acc) (buf := Bf + zlen acc);
      first [exact HAlo | exact Hhead | lia]. }
  intros ms1 (u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & ->).
  unfold GI_MEMCPY.
  eapply evt_cut.
  { eapply memcpy_spec with (src := gz_bytes (lsub (b_data (g_out g)) (x_next (g_x g)) k))
      (junk := firstn (Z.to_nat k) rest).
    - rewrite unsigned_lit by lia. exact Hsrc.
    - rewrite unsigned_lit by lia. exact Hsl.
    - rewrite !unsigned_lit by lia. exact Hdst.
    - rewrite !unsigned_lit by lia. lia.
    - exact MI. }
  intros ms2 (v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m1 & -> & MU1 & WM1 & MI1 & Hc1 & _).
  rewrite ret_pc_even by (unfold PC_GRD_MCPY; lia).
  rewrite !unsigned_lit in MU1, Hc1 by lia.
  destruct (pr_cpy_env st m m1 g (Bf + zlen acc) k Hinv MU1 WM1 MI1 ltac:(lia) ltac:(lia)) as [Henv1 Hfr1].
  apply evt_done. apply K.
  - refine (conj Henv1 (conj Hfr1 (conj _ (conj _ (conj Her (conj Hm (conj Hrok Hcl))))))).
    + exists j. eapply rw_cells_transport; [exact FR| exact MU1| exact WM1|].
      cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I].
    + eapply pfr_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Hsrcg| exact MU1| exact WM1|].
      apply Forall_forall. intros [x y] Hxy. pose proof (Hsep _ Hxy) as D. cbn [fst snd] in D |- *.
      cbn [disjoint_from]. split; [lia| exact I].
  - unfold gz_bytes. rewrite map_app. apply pr_u8arr_app.
    + eapply u8arr_transport; [exact Hb| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [|exact I].
      unfold gz_bytes. rewrite length_map. unfold zlen in *. lia.
    + rewrite length_map. exact (u8arr_of_rw_cells psegs m1 _ _ _ Hc1).
  - eapply u8arr_transport; [exact Hrest| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [lia| exact I].
Qed.

(** The exit with [lft] bytes left: past = 1 when bytes were still wanted at the end of the file, then the return
    with [got = zlen acc]. *)
Lemma pr_exit_at : forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte) (lft : Z)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  pr_inv st m g -> lft = len0 - zlen acc -> 0 <= lft ->
  u8arr psegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = lft -> u8arr psegs m (Bf + zlen acc) rest ->
  x_pos (g_x g) + lft <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g) ->
  frm0 fc ->
  evt psegs (Q (pr_fin (g, acc, lft)) st)
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz lft) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (Bf + zlen acc)) (wz (zlen acc)) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_EXIT) fc None m (seg_rom psegs)).
Proof. rhyps.
  intros g st m acc rest lft ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 F fc
    Hinv Elft Hl0 Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof (pr_sepA st m g Hinv) as DA.
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pr_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0.
  destruct (pr_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA63 & Hsrc & Esk & L16).
  pose proof HA0 as HA'.
  pose proof Hgok as (_ & _ & Ok3 & _ & _ & _ & _ & _ & _ & _ & Ok11 & _).
  unfold in_int in Ok11.
  assert (Hrd : rd_arrG psegs m Bf len0 -> True) by (intros; exact I).
  unfold pr_fin. cbn [fst snd].
  destruct (Z.eq_dec lft 0) as [L0|L0]; [|destruct (Z.eq_dec (g_eof g) 0) as [E0|E0]].
  - (* nothing left: no past *)
    replace (negb (lft =? 0) && negb (g_eof g =? 0)) with false by (rewrite L0; reflexivity). cbv iota.
    eapply evt_mono.
    { eapply grm_exit_nopast with (A := A) (have := x_have (g_x g)) (nxt := nxt) (len := lft) (got := zlen acc);
        first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 & STK2 & GH2).
    assert (MU2' : munch [(A, A + 184)] m m2) by (eapply munch_weaken; [|exact MU2]; intros x _; exact I).
    eapply (pr_exit st m m2 g g acc); [exact Hinv| exact MU2'| exact WM2| exact MI2| | exact Her| exact Hrok| reflexivity|
                                       | exact Hm| rewrite (pr_used0 g Hseek); lia| lia| | exact Hfd| exact Hp0| exact Hfc].
    + eapply pfr_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Hsrc| exact MU2| exact WM2|
                            apply Forall_forall; intros iv _; exact I].
    + eapply bytes_at_transport; [exact (proj1 Hb)| exact MU2| exact I].
    + exists (gz_bytes acc ++ rest).
      split; [unfold gz_bytes; rewrite length_app, length_map; unfold zlen in *; lia|].
      apply pr_u8arr_app.
      * eapply u8arr_transport; [exact Hb| exact MU2| exact WM2| exact I].
      * unfold gz_bytes. rewrite length_map. eapply u8arr_transport; [exact Hu| exact MU2| exact WM2| exact I].
  - (* not at the end: no past *)
    replace (negb (lft =? 0) && negb (g_eof g =? 0)) with false by (rewrite E0; destruct (lft =? 0); reflexivity).
    cbv iota.
    eapply evt_mono.
    { eapply grm_exit_nopast with (A := A) (have := x_have (g_x g)) (nxt := nxt) (len := lft) (got := zlen acc);
        first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 & STK2 & GH2).
    assert (MU2' : munch [(A, A + 184)] m m2) by (eapply munch_weaken; [|exact MU2]; intros x _; exact I).
    eapply (pr_exit st m m2 g g acc); [exact Hinv| exact MU2'| exact WM2| exact MI2| | exact Her| exact Hrok| reflexivity|
                                       | exact Hm| rewrite (pr_used0 g Hseek); lia| lia| | exact Hfd| exact Hp0| exact Hfc].
    + eapply pfr_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Hsrc| exact MU2| exact WM2|
                            apply Forall_forall; intros iv _; exact I].
    + eapply bytes_at_transport; [exact (proj1 Hb)| exact MU2| exact I].
    + exists (gz_bytes acc ++ rest).
      split; [unfold gz_bytes; rewrite length_app, length_map; unfold zlen in *; lia|].
      apply pr_u8arr_app.
      * eapply u8arr_transport; [exact Hb| exact MU2| exact WM2| exact I].
      * unfold gz_bytes. rewrite length_map. eapply u8arr_transport; [exact Hu| exact MU2| exact WM2| exact I].
  - (* bytes wanted at the end: past = 1 *)
    replace (negb (lft =? 0) && negb (g_eof g =? 0)) with true
      by (rewrite (proj2 (Z.eqb_neq _ _) L0), (proj2 (Z.eqb_neq _ _) E0); reflexivity).
    cbv iota.
    eapply evt_mono.
    { eapply grm_exit_past with (A := A) (have := x_have (g_x g)) (nxt := nxt) (len := lft) (got := zlen acc);
        first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 & STK2 & GH2).
    assert (MU2' : munch [(A, A + 184)] m m2) by (exact (pr_munch_136 m m2 MU2)).
    eapply (pr_exit st m m2 g (set_past 1 g) acc); [exact Hinv| exact MU2'| exact WM2| exact MI2| |
                                                   exact (pr_past_er g Her)|
                                                   exact (pr_rd_same g (set_past 1 g) st Hrok eq_refl eq_refl)| reflexivity|
                                                   | exact Hm| rewrite (pr_used0 (set_past 1 g) Hseek);
                                                   cbn [set_past g_x x_pos]; lia| lia| | exact Hfd| exact Hp0| exact Hfc].
    + refine (pr_rel_hd st m m2 g (set_past 1 g) A nxt nxt inp outp (g_start g) skip skip ni no no ti to (g_how g)
                (g_eof g) (g_eof g) (g_past g) 1 rst ao ao pad0 pad1 p1 p2 Hfile (pr_past_ok g Hgok) HA' HA63 Hfields
                Hmem Hz Hdisj Hrng Hsrc MU2' WM2 GH2 _
                (pr_past_fields addr g inp outp nxt (g_start g) skip ni no (g_how g) (g_eof g) (g_past g) rst ao
                   Hfields Hm)
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      change (s_ain (g_strm (set_past 1 g))) with (s_ain (g_strm g)).
      eapply rw_cells_transport; [exact Hzs| exact MU2| exact WM2|].
      cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia.
    + eapply bytes_at_transport; [exact (proj1 Hb)| exact MU2|]. cbn [disjoint_from]. split; [|exact I].
      unfold gz_bytes. rewrite length_map. unfold zlen in *. unfold GZ_STATE_SIZE in DA. lia.
    + exists (gz_bytes acc ++ rest).
      split; [unfold gz_bytes; rewrite length_app, length_map; unfold zlen in *; lia|].
      apply pr_u8arr_app.
      * eapply u8arr_transport; [exact Hb| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [|exact I].
        unfold gz_bytes. rewrite length_map. unfold zlen in *. unfold GZ_STATE_SIZE in DA. lia.
      * unfold gz_bytes. rewrite length_map. eapply u8arr_transport; [exact Hu| exact MU2| exact WM2|].
        cbn [disjoint_from]. split; [|exact I]. unfold zlen in *. unfold GZ_STATE_SIZE in DA. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The G family's own steps                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma pr_munch_4 : forall (m m' : mem), munch [(A, A + 4)] m m' -> munch [(A, A + 184)] m m'.
Proof. intros m m' MU. apply (pr_munch_A m m' A (A + 4)); [lia| lia| exact MU]. Qed.

(** The ranges of a handle's words at the invariant (what the segments ask of the head they read). *)
Lemma pr_nums : forall st m g, pr_inv st m g ->
  0 <= x_have (g_x g) < 2 ^ 31 /\ - 2 ^ 62 <= x_pos (g_x g) <= 2 ^ 62 /\ 0 <= g_size g < 2 ^ 30
  /\ (g_how g = 0 \/ g_how g = 1 \/ g_how g = 2) /\ (g_eof g = 0 \/ g_eof g = 1)
  /\ 0 <= s_ain (g_strm g) < 2 ^ 30 /\ - 2 ^ 31 <= g_err g < 2 ^ 31 /\ 0 <= g_skip g < 2 ^ 63.
Proof.
  intros st m g Hinv. pose proof Hinv as (_ & _ & _ & Hgf & Her & Hm & _).
  destruct Hgf as [_ Hok]. destruct (Hok g eq_refl) as [Hgok _].
  destruct (Her g eq_refl Hm) as (Ehow & _ & _ & _ & Heof & _ & Hain & _ & Hsize & Hwant & _).
  pose proof Hgok as (Ok1 & _ & Ok3 & _ & _ & Ok6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _ & Ok18 & Ok19 & _).
  unfold in_int in Ok18. unfold POS_MAX in Ok3. unfold LOOK, COPY, GZIP in Ehow.
  split; [exact Ok1|]. split; [lia|]. split; [destruct Hsize as [E|E]; lia|]. split; [exact Ehow|].
  split; [exact Heof|]. split; [|split; [exact Ok18| exact Ok16]].
  destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E]; [lia|].
  destruct (Hain E) as (off & _ & Hoff & Hoff2). destruct Hsize as [Sz|Sz]; lia.
Qed.

(** The copy loop's statement at [n] steps of fuel ([pr_main] below proves it for every [n]). *)
Definition pr_loopP (n : nat) : Prop :=
  forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte) (len buf got : Z)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  len = len0 - zlen acc -> buf = Bf + zlen acc -> got = zlen acc ->
  pr_inv st m g -> 0 < len ->
  u8arr psegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len -> u8arr psegs m buf rest ->
  x_pos (g_x g) + len <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g) ->
  frm0 fc ->
  implM psegs (gz_read_loop gops gfuel n g len acc) st (fun x s' ms' => evt psegs (Q (pr_fin x) s') ms')
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom psegs)).

(** The progress update (1.4: both direct arms end here): [k = zlen got] bytes delivered into the caller's buffer and a
    flag [r] in a0; x.pos += k, then the exit ([len = k], or the flag set) or the copy loop again. *)
Lemma pr_prog : forall n, pr_loopP n ->
  forall (gX : G) (st : St) (m : mem) (acc got : list Z) (rest1 : list byte) (r : Z)
    (ra1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x26 x27 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (ms : machine_state),
  ms = MS (mkR ra1 (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (len0 - zlen acc)) (wz r)
               a1 a2 a3 a4 a5 a6 a7 (wz (Bf + zlen acc)) (wz (zlen acc)) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
               (wz (zlen got)) x26 x27 t3 t4 t5 t6)
          F (wz PC_GRP) fc None m (seg_rom psegs) ->
  pr_inv st m gX -> (r = 0 \/ r = -1) -> zlen acc < len0 -> zlen got <= len0 - zlen acc ->
  u8arr psegs m Bf (gz_bytes (acc ++ got)) -> Z.of_nat (length rest1) = len0 - zlen acc - zlen got ->
  u8arr psegs m (Bf + zlen acc + zlen got) rest1 ->
  x_pos (g_x gX) + (len0 - zlen acc) <= gz_used g0 + len0 -> g_seek gX = 0 -> g_fd gX = g_fd g0 ->
  x_pos (g_x g0) <= x_pos (g_x gX) -> frm0 fc ->
  if (len0 - zlen acc - zlen got =? 0) || (r =? -1)
  then evt psegs (Q (pr_fin (set_pos (x_pos (g_x gX) + zlen got) gX, acc ++ got, len0 - zlen acc - zlen got)) st) ms
  else implM psegs (gz_read_loop gops gfuel n (set_pos (x_pos (g_x gX) + zlen got) gX)
                      (len0 - zlen acc - zlen got) (acc ++ got)) st
         (fun x s' ms' => evt psegs (Q (pr_fin x) s') ms') ms.
Proof. rhyps.
  intros n KONT gX st m acc got rest1 r ra1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x26 x27 t3 t4 t5 t6 F fc ms ->
    Hinv Hr Hl Hk Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  assert (Hzk : 0 <= zlen got) by (unfold zlen; lia).
  pose proof (pr_sepA st m gX Hinv) as DA. unfold GZ_STATE_SIZE in DA.
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pr_stk st m gX Hinv) as [STK MI].
  destruct (pr_rel st m gX Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA63 & Hsrc & Esk & L16).
  destruct (pr_nums st m gX Hinv) as (N1 & N2 & _).
  pose proof HB as HB'. unfold POS_MAX in HB'.
  assert (Hpk : - POS_MAX <= x_pos (g_x gX) + zlen got <= POS_MAX) by (unfold POS_MAX; lia).
  set (g' := set_pos (x_pos (g_x gX) + zlen got) gX).
  assert (Hfin : forall m3, munch [(A, A + 136)] m m3 -> wmono psegs m m3 -> mem_inv psegs m3 ->
            grd_frame m3 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
            rw_cells psegs m3 A
              (gz_head (x_have (g_x gX)) nxt (x_pos (g_x gX) + zlen got) (g_mode gX) (g_fd gX) (addr (fst (g_path gX)))
                       (g_size gX) (g_want gX) inp outp (g_direct gX) (g_how gX) (g_start gX) (g_eof gX) (g_past gX)
                       (g_level gX) (g_strategy gX) rst skip (g_seek gX) (g_err gX) (msg_addr addr gX)
                       (pad0_14 gX pad0) pad1) ->
            pr_inv st m3 g' /\ u8arr psegs m3 Bf (gz_bytes (acc ++ got))
            /\ u8arr psegs m3 (Bf + zlen (acc ++ got)) rest1).
  { intros m3 MU3 WM3 MI3 FR3 GH3.
    assert (MU3' : munch [(A, A + 184)] m m3) by (exact (pr_munch_136 m m3 MU3)).
    assert (Hgf3 : gzh st m3 A (Some g')).
    { refine (pr_rel_hd st m m3 gX g' A nxt nxt inp outp (g_start gX) skip skip ni no no ti to (g_how gX)
                (g_eof gX) (g_eof gX) (g_past gX) (g_past gX) rst ao ao pad0 pad1 p1 p2 Hfile
                (pr_pos_ok gX (x_pos (g_x gX) + zlen got) Hgok Hpk) HA0 HA63 Hfields Hmem Hz Hdisj Hrng Hsrc MU3' WM3 GH3 _
                (pr_pos_fields addr gX (x_pos (g_x gX) + zlen got) inp outp nxt (g_start gX) skip ni no (g_how gX)
                   (g_eof gX) (g_past gX) rst ao Hfields)
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      change (s_ain (g_strm g')) with (s_ain (g_strm gX)).
      eapply rw_cells_transport; [exact Hzs| exact MU3| exact WM3|].
      cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
    split; [exact (pr_inv_head st m m3 gX g' Hinv MU3' WM3 MI3 FR3 Hgf3 (pr_pos_er gX _ Her) Hm
                     (pr_rd_same gX g' st Hrok eq_refl eq_refl) eq_refl)|].
    split.
    - eapply u8arr_transport; [exact Hb| exact MU3| exact WM3|]. cbn [disjoint_from]. split; [|exact I].
      unfold gz_bytes. rewrite length_map. pose proof (pr_zlen_app acc got) as Ez.
      unfold zlen in Ez, Hl, Hk, Hz0, Hzk |- *. lia.
    - rewrite pr_zlen_app. replace (Bf + (zlen acc + zlen got)) with (Bf + zlen acc + zlen got) by lia.
      eapply u8arr_transport; [exact Hu| exact MU3| exact WM3|]. cbn [disjoint_from]. split; [|exact I]. lia. }
  (* the exit, for a flag [f]: [len = k] or [f <> 0] *)
  assert (Hexit : forall f, (len0 - zlen acc - zlen got = 0 \/ f <> 0) -> - 2 ^ 63 <= f < 2 ^ 63 ->
            evt psegs (Q (pr_fin (g', acc ++ got, len0 - zlen acc - zlen got)) st)
              (MS (mkR ra1 (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (len0 - zlen acc)) (wz f)
                       a1 a2 a3 a4 a5 a6 a7 (wz (Bf + zlen acc)) (wz (zlen acc)) x20 (wz (-1)) (wz 1) (wz 4294967295)
                       (wz 11) (wz (zlen got)) x26 x27 t3 t4 t5 t6)
                  F (wz PC_GRP) fc None m (seg_rom psegs))).
  { intros f Hf1 Hf2.
    eapply evt_cut.
    { eapply RReadG.grp_exit_ok;
        first [exact HA0 | exact HAlo | exact Hlo0 | exact FR | exact STK | exact Hhead | exact Hf1 | exact MI | lia]. }
    intros ms3 (ra3 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 &
                y3 & y4 & y5 & y6 & m3 & -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
    destruct (Hfin m3 MU3 WM3 MI3 FR3 GH3) as (Hinv3 & Hb3 & Hu3).
    replace (Bf + zlen acc + zlen got) with (Bf + zlen (acc ++ got)) by (rewrite pr_zlen_app; lia).
    replace (zlen acc + zlen got) with (zlen (acc ++ got)) by (rewrite pr_zlen_app; lia).
    eapply (pr_exit_at g' st m3 (acc ++ got) rest1);
      [exact Hinv3| rewrite pr_zlen_app; lia| lia| exact Hb3| exact Hrl| exact Hu3| | exact Hseek| exact Hfd| | exact Hfc].
    - unfold g'. cbn [set_pos set_x g_x x_pos]. lia.
    - unfold g'. cbn [set_pos set_x g_x x_pos]. lia. }
  destruct Hr as [-> | ->].
  - destruct (Z.eq_dec (len0 - zlen acc - zlen got) 0) as [E0|E0].
    + replace ((len0 - zlen acc - zlen got =? 0) || (0 =? -1)) with true by (rewrite E0; reflexivity).
      apply Hexit; [left; exact E0| lia].
    + replace ((len0 - zlen acc - zlen got =? 0) || (0 =? -1)) with false
        by (symmetry; apply orb_false_iff; split; apply Z.eqb_neq; lia).
      eapply implM_evt.
      { eapply RReadG.grp_more_ok;
          first [exact HA0 | exact HAlo | exact Hlo0 | exact FR | exact STK | exact Hhead | exact MI | lia]. }
      intros ms3 (ra3 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y25 & y26 & y27 & y3 & y4 & y5 & y6 &
                  m3 & -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
      destruct (Hfin m3 MU3 WM3 MI3 FR3 GH3) as (Hinv3 & Hb3 & Hu3).
      eapply (KONT g' st m3 (acc ++ got) rest1);
        [rewrite pr_zlen_app; lia| rewrite pr_zlen_app; lia| rewrite pr_zlen_app; lia| exact Hinv3| lia| exact Hb3|
         exact Hrl| | | exact Hseek| exact Hfd| | exact Hfc].
      * replace (Bf + zlen acc + zlen got) with (Bf + zlen (acc ++ got)) by (rewrite pr_zlen_app; lia). exact Hu3.
      * unfold g'. cbn [set_pos set_x g_x x_pos]. lia.
      * unfold g'. cbn [set_pos set_x g_x x_pos]. lia.
  - replace ((len0 - zlen acc - zlen got =? 0) || (-1 =? -1)) with true
      by (symmetry; apply orb_true_iff; right; reflexivity).
    apply Hexit; [right; lia| lia].
Qed.

(** gz_error(state, Z_BUF_ERROR, "unexpected end of file") at the end of the input (eof = 1, nothing pending in [in],
    [out] empty, how = GZIP), returning to [R0] inside gz_read's frame: the invariant for the handle gz_error leaves,
    at [g]'s position, [out] still empty, the caller's buffer untouched. *)
Lemma pr_err : forall (R0 : Z) (g : G) (st : St) (m : mem)
    (s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (K : G -> St -> machine_state -> Prop),
  pr_inv st m g -> g_how g = GZIP -> g_eof g = 1 -> s_ain (g_strm g) = 0 -> x_have (g_x g) = 0 -> frm0 fc ->
  0 <= R0 < 2 ^ 64 -> R0 mod 2 = 0 ->
  (forall (g' : G) (st1 : St) (m1 : mem)
          (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F1 : bvmap 5 word) (fc1 : bv 32),
     pr_inv st1 m1 g' -> frm0 fc1 -> x_have (g_x g') = 0 -> same_posG g g' -> g_eof g' = g_eof g ->
     (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m1 x = m x) ->
     K g' st1
       (MS (mkR (wz R0) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7
                s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F1 (wz R0) fc1 None m1 (seg_rom psegs))) ->
  implM psegs (gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)) st K
    (MS (mkR (wz R0) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) s1v (wz A) (wz (-5)) (wz GDC_MSG_EOF)
             a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F (wz GZ_ERROR_FN) fc None m
        (seg_rom psegs)).
Proof. rhyps. laws.
  intros R0 g st m s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc K
    INV Ehow Heof1 Eain Hhv0 Hfc HR64 HR KK.
  pose proof INV as (Henv & Hfr & [j FR] & Hgz & Her & Hm & Hrok & Hcl).
  destruct (pr_stk st m g INV) as [STK MI].
  pose proof pr_sp' as Hspi. pose proof pr_sp_mod as Hsp112.
  destruct (pr_rel st m g INV) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA63 & Hsrc & Esk & L16).
  pose proof (Her g eq_refl) as Her0.
  destruct (Her0 Hm) as (_ & _ & _ & _ & _ & Hsz0 & _ & _ & _ & _ & _ & _ & _ & _ & Hmok & Hout & _).
  assert (Hsz : g_size g <> 0).
  { intros E. destruct (Hsz0 E) as [_ EL]. rewrite Ehow in EL. unfold GZIP, LOOK in EL. lia. }
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinterr & _ & _ & _ & _ & _ &
                      Hpc & Hplen & _).
  pose proof (own_err_perm dblocks iblocks g Hsz) as HOperm.
  assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (own_err dblocks iblocks g)).
  { unfold own_err. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  pose proof (own_err_sep addr dblocks iblocks g Hsz Hdisj) as HOdisj.
  assert (Hmsgr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs Em.
    pose proof (proj1 (Forall_forall _ _) Hrng (addr p, addr p + (zlen bs + 1))
                  (in_gzfp_owned addr dblocks iblocks g _
                     (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs Em))))
      as H.
    cbn [fst snd] in H. unfold zlen in H. lia. }
  assert (Hpath : cstr psegs m (addr (fst (g_path g))) (snd (g_path g))).
  { pose proof Hmem as (_ & _ & _ & Hp & _). split; [exact (proj1 Hp)| exact Hpc]. }
  assert (Hine : in_int Z_BUF_ERROR) by (unfold in_int, Z_BUF_ERROR; lia).
  assert (HAg : 0 < addr (g_self g)) by (rewrite <- Hfile; exact HA0).
  assert (HAg63 : addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63) by (rewrite <- Hfile; exact HA63).
  pose proof (GZERR g Z_BUF_ERROR (Some msg_unexpected_eof) GDC_MSG_EOF (own_err dblocks iblocks g) nxt inp outp
                (g_start g) skip (g_how g) (g_eof g) (g_past g) rst pad0 pad1 Hine Hinterr HAg HAg63 Hplen Hpin HOdisj
                Hmok Hmsgr) as GE.
  cbv zeta in GE. unfold call_contract in GE.
  change (wz GZ_ERROR_FN) with (wz (gzio_pc FGz_error)).
  assert (Henv' : env c st m ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ own_err dblocks iblocks g)
                    (wz (bv_unsigned sp + -112)) tp lo).
  { eapply Lperm; [exact HOperm| exact Henv]. }
  destruct (PDecompGS.pfd_lit_eof m MI) as (Lc & Lro & Lsl).
  eapply implM_mono.
  { eapply GE; [exact Henv' | | rewrite Hspi; lia | exact Hsp112 | exact Hfc].
    cbv beta. split; [|split; [|split; [|split]]].
    - rewrite <- Hfile. exact Hhead.
    - exact Hpath.
    - rewrite <- Hfile. reflexivity.
    - rewrite pa_gzw_wz. reflexivity.
    - split; [exact Lc|]. split; [exact Lro|]. split; [vm_compute; discriminate|].
      split; [reflexivity| intros _; exact Lsl]. }
  intros g' s' ms' Hp. unfold gz_post in Hp.
  destruct Hp as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F' & fc' & m' & -> &
                  Hfc' & Henv2 & Hfr2 & Hk2 & (Her2 & Hmok2 & Hhead2 & Hmsg2)).
  rewrite (ret_pc_even R0 HR64 HR).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  destruct Her2 as (h & e' & mg & Eg' & He' & Hh'). subst g'.
  assert (Eh0 : h = 0) by (destruct Hh' as [E|E]; [exact E| rewrite E; exact Hhv0]).
  assert (KA : In (A + GZ_OFF_STRM, A + GZ_STATE_SIZE)
                  ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE)
                   :: fp_of addr (own_err dblocks iblocks g)))
    by (left; rewrite Hfile; reflexivity).
  assert (KPe : keeps psegs (kept_erro addr dblocks iblocks g) m m').
  { eapply keeps_sub; [exact Hk2|]. apply not_outside_sub. constructor.
    + exists (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
      cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). right. apply in_fp.
      unfold own_err. apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; exact Hpn|].
      apply in_or_app. right. apply in_or_app. right. exact Hpn. }
  pose proof Hfields as (_ & Hfo & _). destruct (Hfo (conj Hsz (or_introl Hm))) as (po' & Epo' & Eoutp).
  assert (Hout_e : In (po', zlen (b_data (g_out g))) (own_err dblocks iblocks g)).
  { unfold own_err, buf_allocs. rewrite Epo'. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
  pose proof (in_fp addr _ _ Hout_e) as Hoi. cbn [fst snd] in Hoi.
  assert (U2 : u8arr psegs m' outp (gz_bytes (b_data (g_out g)))).
  { pose proof Hmem as (_ & Hou & _). specialize (Hou (conj Hsz (or_introl Hm))).
    apply (GzCall.u8arr_agree psegs m m' _ _ Hou).
    eapply keeps_agree_iv; [exact Hk2| right; exact Hoi| lia|].
    unfold gz_bytes, zlen. rewrite length_map. lia. }
  assert (ZP2 : rw_cells psegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { eapply pa_keeps_cells; [exact Hzs| exact Hk2| exact KA| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  assert (Henv3 : env c s' m' (own (Some (set_msg mg (set_err e' (set_have h g))))) (wz (bv_unsigned sp + -112)) tp lo).
  { rewrite PDecompGS.gerro_same in Henv2 |- *.
    eapply Lperm; [exact (gerro_perm dblocks iblocks g h e' mg _ Hsz eq_refl)| exact Henv2]. }
  assert (Hgf3 : gzh s' m' A (Some (set_msg mg (set_err e' (set_have h g))))).
  { split.
    - split; [exact Hfile|]. rewrite Hfile in ZP2, Hz |- *. rewrite PDecompGS.gerro_same in Hhead2 |- *.
      apply (gerro_rel_h psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_keeps zri_keeps m m' g h e' mg
               (b_data (g_out g)) nxt inp outp (g_start g) skip ni no ti to (g_how g) (g_eof g) (g_past g) rst ao pad0
               pad1 p1 p2);
        first [exact Hh' | exact Hfields | exact Hmem | exact Hz | exact Hdisj | exact Hrng | exact ZP2 | exact Hm
               | exact Hsz | exact Hsrc | exact KPe | exact U2 | reflexivity | exact Hhead2 | idtac].
      intros p bs Em. exact (Hmsg2 p bs Em).
    - intros g1 E. injection E as <-. split; [| split; assumption].
      apply PDecompGS.pfd_ok_err; [exact Hgok| exact Hh'|].
      destruct He' as [-> | ->]; unfold in_int, Z_BUF_ERROR, Z_MEM_ERROR; lia. }
  assert (Her3 : gz_erG (Some (set_msg mg (set_err e' (set_have h g))))).
  { intros g1 E. injection E as <-. rewrite PDecompGS.gerro_same.
    apply gerro_er_h; [exact Her0| exact Hm| | | exact Hh'| | exact Hout].
    + destruct He' as [-> | ->]; [left| right; left]; reflexivity.
    + intros _. exact (conj Heof1 (conj Eain Ehow)).
    + rewrite <- PDecompGS.gerro_same. exact Hmok2. }
  assert (Hrok3 : rd_okG rd_file (Some (set_msg mg (set_err e' (set_have h g)))) s').
  { intros g1 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok g eq_refl Hm)). }
  destruct (pr_call_ret st s' m m' g (set_msg mg (set_err e' (set_have h g))) INV Hfr2 Henv3 Hgf3 Her3 Hm Hrok3)
    as [T2 Hagree].
  eapply KK; [exact T2| exact Hfc'| exact Eh0| | reflexivity| exact Hagree].
  split; [reflexivity| split; [reflexivity| split; reflexivity]].
Qed.

(** [out] empty, not at the end, how LOOK or a small len: gz_fetch, then the copy loop again (0, or -1 with bytes
    left in [out]) or the exit (-1 with [out] empty). *)
Lemma pr_arm_fetch : forall n, pr_loopP n ->
  forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pr_inv st m g -> zlen acc < len0 ->
  u8arr psegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr psegs m (Bf + zlen acc) rest ->
  x_pos (g_x g) + (len0 - zlen acc) <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 ->
  x_pos (g_x g0) <= x_pos (g_x g) -> frm0 fc ->
  x_have (g_x g) = 0 -> (g_eof g = 0 \/ s_ain (g_strm g) <> 0) ->
  (g_how g = LOOK \/ len0 - zlen acc < g_size g * 2) ->
  implM psegs (gz_read_loop gops gfuel (S n) g (len0 - zlen acc) acc) st
    (fun x s' ms' => evt psegs (Q (pr_fin x) s') ms')
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (len0 - zlen acc)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (Bf + zlen acc)) (wz (zlen acc)) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom psegs)).
Proof. rhyps.
  intros n KONT g st m acc rest ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 F fc
    Hinv Hl Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc Hh0 Hne Hsmall.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  apply pr_read_fetch; [lia| exact Hh0| exact Hne| exact Hsmall|].
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pr_nums st m g Hinv) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8).
  destruct (pr_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & _).
  pose proof Hhead as GH0. rewrite Hh0 in GH0.
  assert (Hsmall' : g_how g = 0 \/ len0 - zlen acc < 2 * g_size g) by (unfold LOOK in Hsmall; lia).
  eapply implM_evt.
  { eapply RReadG.grmg_to_fetch_ok;
      first [exact HA0 | exact HAlo | exact Hlo0 | exact GH0 | exact Hzs | exact Hne | exact Hsmall' | lia]. }
  intros ms1 (b1 & y25 & y26 & y27 & ->).
  pose proof (FETCHC g A Hh0) as FC. unfold gz_contract, call_contract in FC.
  eapply implM_mono.
  { change (wz GZ_FETCH) with (wz (gzio_pc FGz_fetch)).
    eapply FC; [exact Henv| cbv beta; unfold rd_liveG; exact (conj (conj Hgf eq_refl) (conj Hm (conj Her Hrok)))|
                rewrite pr_sp'; lia| exact pr_sp_mod| exact Hfc]. }
  intros [g1 r1] st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
  destruct Hres as [(Ec0 & Hr & Hm1 & Hgf1 & Her1 & Hrok1) [Hpos1 _]].
  cbn [fst snd] in Ec0, Hr, Hm1, Hgf1, Her1, Hrok1, Hpos1.
  rewrite ret_pc_even by (unfold PC_GRD_MFETCH; lia).
  destruct (pr_call_ret st st2 m m2 g g1 Hinv Hfr2 Henv2 Hgf1 Her1 Hm1 Hrok1) as [Hinv2 Hagree].
  assert (Hb2 : u8arr psegs m2 Bf (gz_bytes acc)).
  { eapply (GzCall.u8arr_agree psegs); [exact Hb|]. intros x Hx. apply Hagree.
    unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
  assert (Hu2 : u8arr psegs m2 (Bf + zlen acc) rest).
  { eapply (GzCall.u8arr_agree psegs); [exact Hu|]. intros x Hx. apply Hagree. lia. }
  destruct Hpos1 as (P1 & P2 & P3 & P5).
  subst c0. rewrite pa_gzw_wz. cbv beta. cbn [fst snd].
  destruct (pr_nums st2 m2 g1 Hinv2) as (M1 & _).
  destruct (pr_rel st2 m2 g1 Hinv2) as (nxt2 & inp2 & outp2 & skip2 & ni2 & no2 & ti2 & to2 & rst2 & ao2 & q0 & q1 &
    r1' & r2' & Hhead2 & _).
  destruct Hr as [Er|Er]; subst r1.
  - replace ((0 =? -1) && (x_have (g_x g1) =? 0)) with false by reflexivity. cbv iota.
    eapply implM_evt; [eapply grm_fetch_ok with (A := A) (r := 0);
                         first [exact HA0 | exact HAlo | exact Hlo0 | exact Hhead2 | (left; reflexivity) | lia]|].
    intros ms3 (a0' & ->).
    eapply KONT; [reflexivity| reflexivity| reflexivity| exact Hinv2| lia| exact Hb2| exact Hrl| exact Hu2|
                  rewrite P1; exact Hpos| exact (eq_trans P2 Hseek)| exact (eq_trans P5 Hfd)| rewrite P1; exact Hp0|
                  exact Hfc2].
  - destruct (Z.eq_dec (x_have (g_x g1)) 0) as [E1|E1].
    + replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with true by (rewrite E1; reflexivity). cbv iota.
      pose proof Hhead2 as GH2. rewrite E1 in GH2.
      eapply evt_mono; [eapply grm_fetch_m1 with (A := A);
                          first [exact HA0 | exact HAlo | exact Hlo0 | exact GH2 | lia]|].
      intros ms3 (a0' & ->).
      eapply (pr_exit_at g1 st2 m2 acc rest); [exact Hinv2| reflexivity| lia| exact Hb2| exact Hrl| exact Hu2|
                                              rewrite P1; exact Hpos| exact (eq_trans P2 Hseek)| exact (eq_trans P5 Hfd)|
                                              rewrite P1; exact Hp0| exact Hfc2].
    + replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with false
        by (symmetry; apply andb_false_iff; right; apply Z.eqb_neq; exact E1).
      cbv iota.
      eapply implM_evt; [eapply grm_fetch_ok with (A := A) (r := -1);
                           first [exact HA0 | exact HAlo | exact Hlo0 | exact Hhead2
                                  | (right; split; [reflexivity| exact E1]) | lia]|].
      intros ms3 (a0' & ->).
      eapply KONT; [reflexivity| reflexivity| reflexivity| exact Hinv2| lia| exact Hb2| exact Hrl| exact Hu2|
                    rewrite P1; exact Hpos| exact (eq_trans P2 Hseek)| exact (eq_trans P5 Hfd)| rewrite P1; exact Hp0|
                    exact Hfc2].
Qed.

(** [out] empty, not at the end, how COPY and a large len: the direct COPY arm ([COPYARM]), then the progress
    update. *)
Lemma pr_arm_copy : forall n, pr_loopP n ->
  forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pr_inv st m g -> zlen acc < len0 ->
  u8arr psegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr psegs m (Bf + zlen acc) rest ->
  x_pos (g_x g) + (len0 - zlen acc) <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 ->
  x_pos (g_x g0) <= x_pos (g_x g) -> frm0 fc ->
  x_have (g_x g) = 0 -> (g_eof g = 0 \/ s_ain (g_strm g) <> 0) -> g_how g = COPY ->
  g_size g * 2 <= len0 - zlen acc ->
  implM psegs (gz_read_loop gops gfuel (S n) g (len0 - zlen acc) acc) st
    (fun x s' ms' => evt psegs (Q (pr_fin x) s') ms')
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (len0 - zlen acc)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (Bf + zlen acc)) (wz (zlen acc)) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom psegs)).
Proof. rhyps.
  intros n KONT g st m acc rest ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 F fc
    Hinv Hl Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc Hh0 Hne Hc Hbig.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  apply pr_read_copy; [lia| exact Hh0| exact Hne| exact Hc| exact Hbig|].
  assert (Hpm : x_pos (g_x g) + (len0 - zlen acc) <= POS_MAX) by lia.
  eapply (COPYARM g st m acc rest);
    [exact Hinv| exact Hh0| exact Hne| exact Hc| exact Hbig| exact Hl| exact Hb| exact Hrl| exact Hu| exact Hpm|
     exact Hfc|].
  intros g1 got r st1 m1 rest1 ra1 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 y20 y26 y27 u3 u4 u5 u6 F1 fc1
    Hinv1 Hfc1 Hr Hk Hb1 Hrl1 Hu1 Hh1 Hpos1.
  cbv beta. cbn [fst snd].
  destruct Hpos1 as (Ep & Es & Ek & Ef).
  match goal with |- (if ?cc then evt psegs ?X ?ms0 else ?Y) =>
    cut (if cc then X ms0 else Y); [destruct cc; [intros H; apply evt_done; exact H| exact (fun H => H)]|] end.
  cbv beta.
  eapply (pr_prog n KONT g1 st1 m1 acc got rest1 r);
    [reflexivity| exact Hinv1| exact Hr| exact Hl| exact Hk| exact Hb1| exact Hrl1| exact Hu1| rewrite Ep; exact Hpos|
     exact (eq_trans Es Hseek)| exact (eq_trans Ef Hfd)| rewrite Ep; exact Hp0| exact Hfc1].
Qed.

(** [out] empty, not at the end, how GZIP and a large len: next_out / avail_out := the caller's buffer, gz_decomp,
    x.have := 0 (1.4 stores it after both results), then the progress update. *)
Lemma pr_arm_gzip : forall n, pr_loopP n ->
  forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pr_inv st m g -> zlen acc < len0 ->
  u8arr psegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr psegs m (Bf + zlen acc) rest ->
  x_pos (g_x g) + (len0 - zlen acc) <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 ->
  x_pos (g_x g0) <= x_pos (g_x g) -> frm0 fc ->
  x_have (g_x g) = 0 -> (g_eof g = 0 \/ s_ain (g_strm g) <> 0) -> g_how g <> LOOK -> g_how g <> COPY ->
  g_size g * 2 <= len0 - zlen acc ->
  implM psegs (gz_read_loop gops gfuel (S n) g (len0 - zlen acc) acc) st
    (fun x s' ms' => evt psegs (Q (pr_fin x) s') ms')
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (len0 - zlen acc)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (Bf + zlen acc)) (wz (zlen acc)) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom psegs)).
Proof. rhyps.
  intros n KONT g st m acc rest ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 F fc
    Hinv Hl Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc Hh0 Hne HwL HwC Hbig.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  apply pr_read_gzip; [lia| exact Hh0| exact Hne| exact HwL| exact HwC| exact Hbig|].
  laws.
  pose proof (pr_sepA st m g Hinv) as DA. unfold GZ_STATE_SIZE in DA.
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pr_stk st m g Hinv) as [STK MI].
  destruct (pr_nums st m g Hinv) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8).
  destruct (pr_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA63 & Hsrc & Esk & L16).
  assert (HwL' : g_how g <> 0) by exact HwL.
  assert (HwC' : g_how g <> 1) by exact HwC.
  assert (Ehow : g_how g = GZIP) by (unfold GZIP; lia).
  pose proof Hhead as GH0. rewrite Hh0 in GH0.
  (* next_out = buf, avail_out = len, to gz_decomp *)
  eapply implM_evt.
  { eapply RReadG.grmg_to_gzip_ok;
      first [exact HA0 | exact HAlo | exact Hlo0 | exact GH0 | exact Hzs | exact Hne | exact HwL' | exact HwC' | exact MI
             | lia]. }
  intros ms1 (a1' & m1 & -> & GH1 & ZP1 & MU1 & WM1 & MI1).
  assert (MU1' : munch [(A, A + 184)] m m1) by (exact (pr_munch_zs m m1 MU1)).
  assert (FR1 : grd_frame m1 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  { exists j. eapply rw_cells_transport; [exact FR| exact MU1| exact WM1|].
    cbn [disjoint_from cells_size csize Nat.add]. split; [|exact I]. unfold GZ_STATE_SIZE in HAlo. lia. }
  set (ga := set_aout (len0 - zlen acc) g).
  assert (Hk32 : 0 <= len0 - zlen acc < 2 ^ 32) by lia.
  assert (Hgfa : gzh st m1 A (Some ga)).
  { refine (pr_rel_hd st m m1 g ga A nxt nxt inp outp (g_start g) skip skip ni no (Bf + zlen acc) ti to (g_how g)
              (g_eof g) (g_eof g) (g_past g) (g_past g) rst ao (len0 - zlen acc) pad0 pad1 p1 p2 Hfile
              (pr_aout_ok g (len0 - zlen acc) Hgok Hm Hk32) HA0 HA63 Hfields Hmem Hz Hdisj Hrng Hsrc MU1' WM1 _ _
              (pr_aout_fields addr g (len0 - zlen acc) inp outp nxt (g_start g) skip ni no (g_how g) (g_eof g)
                 (g_past g) rst ao (Bf + zlen acc) (len0 - zlen acc) Hfields Hm)
              eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
    - change (x_have (g_x ga)) with (x_have (g_x g)). rewrite Hh0. exact GH1.
    - change (s_ain (g_strm ga)) with (s_ain (g_strm g)). exact ZP1. }
  assert (Hera : gz_erG (Some ga)) by (exact (pr_aout_er g _ Her)).
  assert (Hroka : rd_okG rd_file (Some ga) st) by (exact (pr_rd_same g ga st Hrok eq_refl eq_refl)).
  pose proof (pr_inv_head st m m1 g ga Hinv MU1' WM1 MI1 FR1 Hgfa Hera Hm Hroka eq_refl) as Hinva.
  pose proof Hinva as (Henva & _).
  assert (Hcl112 : client c st (wz (bv_unsigned sp + -112)) Bf len0).
  { eapply CLSP; [exact Hcl| rewrite pr_sp'; lia]. }
  assert (Hu1 : u8arr psegs m1 (Bf + zlen acc) rest).
  { eapply u8arr_transport; [exact Hu| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [|exact I]. lia. }
  assert (Hb1 : u8arr psegs m1 Bf (gz_bytes acc)).
  { eapply u8arr_transport; [exact Hb| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [|exact I].
    unfold gz_bytes. rewrite length_map. unfold zlen in *. lia. }
  (* gz_decomp(state), into the caller's buffer at [Bf + zlen acc] *)
  assert (Eao : s_aout (g_strm ga) = len0 - zlen acc) by reflexivity.
  assert (Ehow2 : g_how ga = GZIP) by exact Ehow.
  assert (Haout2 : 0 < s_aout (g_strm ga) < 2 ^ 31) by (rewrite Eao; lia).
  assert (Hoff2 : true = true -> buf_offimg ga (Bf + zlen acc)).
  { intros _. unfold buf_offimg. rewrite Eao. pose proof HBimg as HI.
    cbv [GzReadContractsG.rd_offimgN GzReadContractsGNr.rd_offimgN] in HI. lia. }
  pose proof (DECOMPC ga A (Bf + zlen acc) Ehow2 Haout2 Hoff2) as DC. unfold gz_contract, call_contract in DC.
  eapply implM_mono.
  { change (wz GDC_DECOMP) with (wz (gzio_pc FGz_decomp)).
    eapply DC; [exact Henva| | rewrite pr_sp'; lia| exact pr_sp_mod| exact Hfc].
    cbv beta. split; [unfold rd_liveG; exact (conj (conj Hgfa eq_refl) (conj Hm (conj Hera Hroka)))|].
    split; [|split; [intros C; discriminate C|]].
    - rewrite Eao. exact (pr_zs_out m1 _ _ _ _ _ _ _ _ _ ZP1).
    - intros _. unfold rd_bufG. rewrite Eao. split; [lia|]. split; [lia|].
      split; [apply (CLSUB c st _ Bf len0); [exact Hcl112| lia| lia| lia]|].
      exists rest. split; [exact Hrl| exact Hu1]. }
  intros [[gb accb] rb] s' ms' Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & _ & Hres).
  destruct Hres as (Ec0 & Hr & Hmb & _ & Hwd & Hposb & Hbb & _ & Hhv).
  cbn [fst snd] in Ec0, Hr, Hmb, Hwd, Hposb, Hbb, Hhv, Henv2, Hfr2.
  rewrite ret_pc_even by (unfold PC_GRD_MDEC; lia).
  subst c0. rewrite pa_gzw_wz. cbv beta. cbn [fst snd].
  destruct (Hwd eq_refl) as [Hw4 Hclz].
  destruct (Hbb eq_refl) as [Hbytes Harr0].
  destruct (Hhv eq_refl) as [Ehv Hkl0].
  assert (Hkl : zlen accb <= len0 - zlen acc) by exact Hkl0.
  assert (Harr : rd_arrG psegs m2 (Bf + zlen acc) (len0 - zlen acc)) by exact Harr0.
  destruct Harr as (bsb & Hbsl & Ubs).
  assert (Hposb' : same_posG g gb) by exact Hposb.
  destruct Hposb' as (Ep & Es & Ek & Ef).
  assert (Hzk : 0 <= zlen accb) by (unfold zlen; lia).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  rewrite Ehv. rewrite Ehv in Hw4.
  (* the bytes gz_decomp delivered, and the rest of the caller's buffer *)
  assert (Hsp1 : 0 <= zlen accb <= Z.of_nat (length bsb)) by lia.
  destruct (pr_u8arr_split m2 (Bf + zlen acc) bsb (zlen accb) Ubs Hsp1) as [_ Urest].
  assert (Udel : u8arr psegs m2 (Bf + zlen acc) (gz_bytes accb)).
  { split; [exact Hbytes|]. destruct Ubs as [_ Wbs]. rewrite Hbsl in Wbs.
    assert (Hsp2 : 0 <= zlen accb <= len0 - zlen acc) by lia.
    destruct (pr_wr_at_split m2 (Bf + zlen acc) (len0 - zlen acc) (zlen accb) Wbs Hsp2) as [W1 _].
    unfold gz_bytes. rewrite length_map. unfold zlen in W1. exact W1. }
  assert (Hle1 : Bf <= Bf + zlen acc) by lia.
  assert (Hle2 : 0 <= len0 - zlen acc) by lia.
  assert (Hle3 : Bf + zlen acc + (len0 - zlen acc) <= Bf + len0) by lia.
  (* after x.have = 0 is stored: the handle [set_have 0 gb] (gz_decomp's clause for that store), the invariant, the
     buffer *)
  assert (AFT : forall m3, munch [(A, A + 4)] m2 m3 -> wmono psegs m2 m3 -> mem_inv psegs m3 ->
            rw_cells psegs m3 A [C4 (wz 0)] ->
            pr_inv s' m3 (set_have 0 gb) /\ u8arr psegs m3 Bf (gz_bytes (acc ++ accb))
            /\ u8arr psegs m3 (Bf + zlen acc + zlen accb) (skipn (Z.to_nat (zlen accb)) bsb)).
  { intros m3 MU3 WM3 MI3 GH3.
    assert (B3 : bytes_at psegs m3 A (le4 (wz 0))).
    { destruct GH3 as [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. }
    assert (AG : forall a : word, bv_unsigned a < A \/ A + 4 <= bv_unsigned a -> m3 a = m2 a).
    { intros a Ha. apply MU3. cbn [outside]. split; [lia| exact I]. }
    destruct (Hclz m3 AG B3) as (Hgf3 & Her3 & Hrok3).
    assert (Hgf3' : gzh s' m3 A (Some (set_have 0 gb))) by exact Hgf3.
    pose proof Hgf3' as [[Hfile3 _] _].
    assert (Hfileb : A = addr (g_self gb)) by exact Hfile3.
    destruct (Lown c s' m2 m3 _ _ tp lo Henv2 (pr_munch_head m2 m3 gb Hfileb (pr_munch_4 m2 m3 MU3) _) WM3 MI3)
      as [Henv3 Hfr23].
    assert (Hfr3 : frame c st s' m1 m3 (wz (bv_unsigned sp + -112))
                     [(Bf + zlen acc, Bf + zlen acc + (len0 - zlen acc))]).
    { refine (Ltrans _ _ _ _ _ _ _ _ _ Hfr2
                (Lmono c s' s' m2 m3 (wz (bv_unsigned sp + -112)) (wz (bv_unsigned sp + -112)) [] _ Hfr23
                   (Z.le_refl _) (fun x _ => I))). }
    destruct (pr_call_ret_buf st s' m1 m3 ga (set_have 0 gb) (Bf + zlen acc) (len0 - zlen acc) Hinva Hfr3 Henv3 Hgf3'
                Her3 Hmb Hrok3 Hle1 Hle2 Hle3) as [Hinv3 Hagree].
    split; [exact Hinv3|]. split.
    - unfold gz_bytes. rewrite map_app. apply pr_u8arr_app.
      + apply (GzCall.u8arr_agree psegs m1 m3 _ _ Hb1). intros x Hx.
        apply Hagree; unfold gz_bytes in Hx; rewrite length_map in Hx; unfold zlen in *; lia.
      + rewrite length_map. eapply u8arr_transport; [exact Udel| exact MU3| exact WM3|].
        cbn [disjoint_from]. split; [|exact I]. unfold gz_bytes. rewrite length_map. unfold zlen in *. lia.
    - eapply u8arr_transport; [exact Urest| exact MU3| exact WM3|]. cbn [disjoint_from]. split; [|exact I].
      rewrite length_skipn. lia. }
  assert (Ep' : x_pos (g_x (set_have 0 gb)) = x_pos (g_x g)) by exact Ep.
  match goal with |- (if ?cc then evt psegs ?X ?ms0 else implM psegs ?Y ?s0 ?Z ?ms0) =>
    cut (evt psegs (fun ms' => if cc then X ms' else implM psegs Y s0 Z ms') ms0);
    [destruct cc; [exact (fun H => H)| intros H; apply pr_implM_of_evt; exact H]|] end.
  eapply evt_mono.
  { eapply RReadG.grz_haveW_ok; first [exact HA0 | exact HAlo | exact Hlo0 | exact Hw4 | exact MI2 | lia]. }
  intros ms3 (m3 & -> & GH3 & MU3 & WM3 & MI3).
  destruct (AFT m3 MU3 WM3 MI3 GH3) as (Hinv3 & Hb3 & Hu3).
  cbv beta.
  eapply (pr_prog n KONT (set_have 0 gb) s' m3 acc accb (skipn (Z.to_nat (zlen accb)) bsb) rb);
    [reflexivity| exact Hinv3| exact Hr| exact Hl| exact Hkl| exact Hb3| rewrite length_skipn; lia| exact Hu3|
     rewrite Ep'; exact Hpos| exact (eq_trans Es Hseek)| exact (eq_trans Ef Hfd)| rewrite Ep'; exact Hp0| exact Hfc2].
Qed.

(** [out] empty at the end of the input: Z_BUF_ERROR inside a gzip member with no error yet, then the exit. *)
Lemma pr_arm_end : forall n (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pr_inv st m g -> zlen acc < len0 ->
  u8arr psegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr psegs m (Bf + zlen acc) rest ->
  x_pos (g_x g) + (len0 - zlen acc) <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 ->
  x_pos (g_x g0) <= x_pos (g_x g) -> frm0 fc ->
  x_have (g_x g) = 0 -> g_eof g <> 0 -> s_ain (g_strm g) = 0 ->
  implM psegs (gz_read_loop gops gfuel (S n) g (len0 - zlen acc) acc) st
    (fun x s' ms' => evt psegs (Q (pr_fin x) s') ms')
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (len0 - zlen acc)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (Bf + zlen acc)) (wz (zlen acc)) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom psegs)).
Proof. rhyps.
  intros n g st m acc rest ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 F fc
    Hinv Hl Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc Hh0 He Eain.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  apply pr_read_end; [exact Hh0| exact He| exact Eain|].
  destruct (pr_nums st m g Hinv) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8).
  destruct (pr_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & _).
  pose proof Hhead as GH0. rewrite Hh0 in GH0.
  pose proof Hzs as ZS0. rewrite Eain in ZS0.
  destruct ((g_how g =? GZIP) && (g_err g =? Z_OK)) eqn:Ege; cbv iota.
  - apply andb_true_iff in Ege. destruct Ege as [Ege1 Ege2]. apply Z.eqb_eq in Ege1. apply Z.eqb_eq in Ege2.
    assert (Heof1 : g_eof g = 1) by lia.
    pose proof GH0 as GHe. rewrite Ege2 in GHe.
    eapply implM_evt.
    { eapply grm_eof_err with (A := A) (len := len0 - zlen acc) (buf := Bf + zlen acc) (got := zlen acc);
        first [exact HA0 | exact HAlo | exact Hlo0 | exact GHe | exact ZS0 | exact Ege1 | lia]. }
    intros ms1 (u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & ->).
    eapply (pr_err PC_GRD_EXIT g st m); [exact Hinv| exact Ege1| exact Heof1| exact Eain| exact Hh0| exact Hfc|
                                        unfold PC_GRD_EXIT; lia| unfold PC_GRD_EXIT; reflexivity|].
    intros g' st1 m1 v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F1 fc1 Hinv1 Hfc1 Hh1 Hpos1 Heof' Hagree.
    apply evt_done.
    destruct Hpos1 as (P1 & P2 & P3 & P5).
    assert (Hb1 : u8arr psegs m1 Bf (gz_bytes acc)).
    { eapply (GzCall.u8arr_agree psegs); [exact Hb|]. intros x Hx. apply Hagree.
      unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
    assert (Hu1 : u8arr psegs m1 (Bf + zlen acc) rest).
    { eapply (GzCall.u8arr_agree psegs); [exact Hu|]. intros x Hx. apply Hagree. lia. }
    eapply (pr_exit_at g' st1 m1 acc rest); [exact Hinv1| reflexivity| lia| exact Hb1| exact Hrl| exact Hu1|
                                            rewrite P1; exact Hpos| exact (eq_trans P2 Hseek)| exact (eq_trans P5 Hfd)|
                                            rewrite P1; exact Hp0| exact Hfc1].
  - apply pr_implM_gret. apply evt_done.
    assert (Hnz : g_how g <> 2 \/ g_err g <> 0).
    { apply andb_false_iff in Ege. destruct Ege as [E|E]; apply Z.eqb_neq in E; [left| right]; exact E. }
    eapply evt_mono.
    { eapply grm_eof_skip with (A := A) (len := len0 - zlen acc) (buf := Bf + zlen acc) (got := zlen acc);
        first [exact HA0 | exact HAlo | exact Hlo0 | exact GH0 | exact ZS0 | exact Hnz | exact He | lia]. }
    intros ms1 (u0 & u1 & u2 & u3 & ->).
    eapply (pr_exit_at g st m acc rest); [exact Hinv| reflexivity| lia| exact Hb| exact Hrl| exact Hu| exact Hpos|
                                         exact Hseek| exact Hfd| exact Hp0| exact Hfc].
Qed.

(** The copy loop. *)
Lemma pr_main : forall n, pr_loopP n.
Proof. rhyps.
  induction n as [|n IH]; intros g st m acc rest len buf got ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27
    t3 t4 t5 t6 F fc Elen Ebuf Egot Hinv Hl Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc.
  { cbn [gz_read_loop]. apply pr_implM_gunr. }
  subst len buf got.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  assert (Hl' : zlen acc < len0) by lia.
  destruct (pr_nums st m g Hinv) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8).
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh0|Hh].
  - assert (Hend : (g_eof g <> 0 /\ s_ain (g_strm g) = 0) \/ (g_eof g = 0 \/ s_ain (g_strm g) <> 0)) by lia.
    destruct Hend as [[He Ea0]|Hne].
    + (* at the end of the input *)
      eapply (pr_arm_end n g st m acc rest);
        [exact Hinv| exact Hl'| exact Hb| exact Hrl| exact Hu| exact Hpos| exact Hseek| exact Hfd| exact Hp0| exact Hfc|
         exact Hh0| exact He| exact Ea0].
    + assert (Hsel : (g_how g = LOOK \/ len0 - zlen acc < g_size g * 2)
                     \/ (g_how g <> LOOK /\ g_size g * 2 <= len0 - zlen acc)).
      { destruct (Z.eq_dec (g_how g) LOOK) as [E|E]; [left; left; exact E|].
        destruct (Z_lt_le_dec (len0 - zlen acc) (g_size g * 2)) as [L|L];
          [left; right; exact L| right; split; assumption]. }
      destruct Hsel as [Hsmall|[Hlk Hbg]].
      * (* how LOOK or a small len: gz_fetch *)
        eapply (pr_arm_fetch n IH g st m acc rest);
          [exact Hinv| exact Hl'| exact Hb| exact Hrl| exact Hu| exact Hpos| exact Hseek| exact Hfd| exact Hp0| exact Hfc|
           exact Hh0| exact Hne| exact Hsmall].
      * destruct (Z.eq_dec (g_how g) COPY) as [Hc|Hc].
        -- (* how COPY, a large len: read into the caller's buffer *)
           eapply (pr_arm_copy n IH g st m acc rest);
             [exact Hinv| exact Hl'| exact Hb| exact Hrl| exact Hu| exact Hpos| exact Hseek| exact Hfd| exact Hp0|
              exact Hfc| exact Hh0| exact Hne| exact Hc| exact Hbg].
        -- (* how GZIP, a large len: gz_decomp into the caller's buffer *)
           eapply (pr_arm_gzip n IH g st m acc rest);
             [exact Hinv| exact Hl'| exact Hb| exact Hrl| exact Hu| exact Hpos| exact Hseek| exact Hfd| exact Hp0|
              exact Hfc| exact Hh0| exact Hne| exact Hlk| exact Hc| exact Hbg].
  - (* bytes in [out]: copy *)
    apply pr_read_have; [lia| exact Hh|].
    pose proof (pr_sepA st m g Hinv) as DA.
    pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
    destruct (pr_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
      Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA63 & Hsrc & Esk & L16).
    pose proof (pr_er_have g Her Hm Hh) as [Hn0 Hhv].
    pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok23 & _).
    pose proof HB as HB'. unfold POS_MAX in HB'.
    assert (Hol : out_live g) by (split; [lia| left; exact Hm]).
    pose proof (Ok23 Hol) as Hlo_out. rewrite Hm, Z.eqb_refl in Hlo_out.
    set (k := Z.min (len0 - zlen acc) (x_have (g_x g))) in *.
    assert (Ek : k = Z.min (len0 - zlen acc) (x_have (g_x g))) by reflexivity.
    assert (Hk1 : 0 < k <= x_have (g_x g)) by lia.
    assert (Hk2 : x_pos (g_x g) + k <= POS_MAX) by (unfold POS_MAX; lia).
    assert (Hlb : zlen (lsub (b_data (g_out g)) (x_next (g_x g)) k) = k) by (apply pr_lsub_len; lia).
    match goal with |- (if ?cc then evt psegs ?X ?ms0 else implM psegs ?Y ?s0 ?Z ?ms0) =>
      cut (evt psegs (fun ms' => if cc then X ms' else implM psegs Y s0 Z ms') ms0);
      [destruct cc; [exact (fun H => H)| intros H; apply pr_implM_of_evt; exact H]|] end.
    eapply pr_cpy; [exact Hinv| exact Hh| lia| exact Hb| exact Hrl| exact Hu|].
    intros m1 w0 w1 w2 b0 b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 Hinv1 Hb1 Hu1. cbv beta.
    fold k in Hb1, Hu1 |- *.
    pose proof Hinv1 as (Henv1 & Hfr1 & FR1 & Hgf1 & _).
    destruct (pr_stk st m1 g Hinv1) as [STK1 MI1].
    destruct (pr_rel st m1 g Hinv1) as (nxt1 & inp1 & outp1 & skip1 & ni1 & no1 & ti1 & to1 & rst1 & ao1 & q0 & q1 &
      r1 & r2 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1 & _).
    pose proof Hfields1 as (_ & Fout1 & Fnxt1 & _).
    destruct (Fout1 Hol) as (po1 & Eout1 & Eoutp1).
    pose proof (Fnxt1 Hol (fun _ => Hh)) as Enxt1.
    assert (Hpo1 : In (addr po1, addr po1 + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
    { change (In (addr po1, addr po1 + zlen (b_data (g_out g)))
                 ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. apply (in_fp addr _ (po1, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Eout1]. }
    pose proof Hrng1 as Hrng1'. rewrite Forall_forall in Hrng1'. pose proof (Hrng1' _ Hpo1) as Rpo1. cbn [fst snd] in Rpo1.
    assert (Hgf2 : forall m2, munch [(A, A + 136)] m1 m2 -> wmono psegs m1 m2 ->
              rw_cells psegs m2 A
                (gz_head (x_have (g_x g) - k) (nxt1 + k) (x_pos (g_x g) + k) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                         (g_size g) (g_want g) inp1 outp1 (g_direct g) (g_how g) (g_start g) (g_eof g) (g_past g)
                         (g_level g) (g_strategy g) rst1 skip1 (g_seek g) (g_err g) (msg_addr addr g)
                         (pad0_14 g q0) q1) ->
              gzh st m2 A (Some (pr_upd g k))).
    { intros m2 MU2 WM2 GH2.
      assert (MU2' : munch [(A, A + 184)] m1 m2) by (exact (pr_munch_136 m1 m2 MU2)).
      refine (pr_rel_hd st m1 m2 g (pr_upd g k) A nxt1 (nxt1 + k) inp1 outp1 (g_start g) skip1 skip1 ni1 no1 no1 ti1 to1
                (g_how g) (g_eof g) (g_eof g) (g_past g) (g_past g) rst1 ao1 ao1 q0 q1 r1 r2 Hfile
                (pr_upd_ok g k Hgok Hhv Hk1 Hk2) HA0 HA63 Hfields1 Hmem1 Hz1 Hdisj1 Hrng1 Hsrc MU2' WM2
                GH2 _ (pr_upd_fields addr g k inp1 outp1 nxt1 (g_start g) skip1 ni1 no1 (g_how g) (g_eof g) (g_past g) rst1
                         ao1 Hfields1 Hm Hk1)
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      change (s_ain (g_strm (pr_upd g k))) with (s_ain (g_strm g)).
      eapply rw_cells_transport; [exact Hzs1| exact MU2| exact WM2|].
      cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
    pose proof (pr_sepA st m1 g Hinv1) as DA1.
    assert (Hcond : forall m2, munch [(A, A + 136)] m1 m2 -> wmono psegs m1 m2 ->
              u8arr psegs m2 Bf (gz_bytes (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k))
              /\ u8arr psegs m2 (Bf + zlen (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k)) (skipn (Z.to_nat k) rest)).
    { intros m2 MU2 WM2. rewrite pr_zlen_app, Hlb. split.
      - eapply u8arr_transport; [exact Hb1| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [|exact I].
        unfold gz_bytes. rewrite length_map.
        pose proof (pr_zlen_app acc (lsub (b_data (g_out g)) (x_next (g_x g)) k)) as Ez.
        unfold zlen in Ez, Hlb, Hl, Hl', Hz0, Ek |- *. unfold GZ_STATE_SIZE in DA1. lia.
      - replace (Bf + (zlen acc + k)) with (Bf + zlen acc + k) by lia.
        eapply u8arr_transport; [exact Hu1| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [|exact I].
        rewrite length_skipn. unfold GZ_STATE_SIZE in DA1. lia. }
    destruct ((len0 - zlen acc - k =? 0) || negb (g_err g =? Z_OK)) eqn:Ec.
    + (* the last copy, or a deferred error: the exit *)
      assert (Hx : len0 - zlen acc - k = 0 \/ g_err g <> 0).
      { apply orb_true_iff in Ec. destruct Ec as [E|E]; [left; apply Z.eqb_eq; exact E|].
        right. apply negb_true_iff in E. apply Z.eqb_neq in E. exact E. }
      eapply evt_cut.
      { eapply grm_cpy_exit with (A := A) (have := x_have (g_x g)) (nxt := nxt1) (len := len0 - zlen acc)
          (buf := Bf + zlen acc) (got := zlen acc) (k := k);
          first [exact HA0 | exact HAlo | exact Hlo0 | exact FR1 | exact STK1 | exact Hhead1 | exact Hx | exact MI1 | lia]. }
      intros ms3 (ra3 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 &
                  y3 & y4 & y5 & y6 & m2 & -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
      pose proof (Hgf2 m2 MU2 WM2 GH2) as Hgf3.
      assert (MU2' : munch [(A, A + 184)] m1 m2) by (exact (pr_munch_136 m1 m2 MU2)).
      pose proof (pr_inv_head st m1 m2 g (pr_upd g k) Hinv1 MU2' WM2 MI2 FR2 Hgf3 (pr_upd_er g k Her Hm Hk1) Hm
                    (pr_rd_same g (pr_upd g k) st Hrok eq_refl eq_refl) eq_refl) as Hinv3.
      destruct (Hcond m2 MU2 WM2) as [Hb3 Hu3].
      replace (zlen acc + k) with (zlen (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k)) by (rewrite pr_zlen_app, Hlb; lia).
      replace (Bf + zlen acc + k) with (Bf + zlen (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k))
        by (rewrite pr_zlen_app, Hlb; lia).
      eapply (pr_exit_at (pr_upd g k) st m2 (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k) (skipn (Z.to_nat k) rest));
        [exact Hinv3| rewrite pr_zlen_app, Hlb; lia| lia| exact Hb3| rewrite length_skipn; lia| exact Hu3|
         unfold pr_upd; cbn [set_pos set_have set_xnext set_x g_x x_pos]; lia| exact Hseek| exact Hfd|
         unfold pr_upd; cbn [set_pos set_have set_xnext set_x g_x x_pos]; lia| exact Hfc].
    + (* a copy, then the loop again *)
      assert (Hx : len0 - zlen acc - k <> 0 /\ g_err g = 0).
      { apply orb_false_iff in Ec. destruct Ec as [E1 E2]. apply Z.eqb_neq in E1. apply negb_false_iff in E2.
        apply Z.eqb_eq in E2. exact (conj E1 E2). }
      destruct Hx as [Hx1 Hx2]. rewrite Hx2 in Hhead1.
      eapply implM_evt.
      { eapply grm_cpy_more with (A := A) (have := x_have (g_x g)) (nxt := nxt1) (len := len0 - zlen acc)
          (buf := Bf + zlen acc) (got := zlen acc) (k := k);
          first [exact HA0 | exact HAlo | exact Hlo0 | exact FR1 | exact STK1 | exact Hhead1 | exact MI1 | lia]. }
      intros ms2 (ra2 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y25 & y26 & y27 & y3 & y4 & y5 & y6 &
                  m2 & -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
      rewrite <- Hx2 in GH2.
      pose proof (Hgf2 m2 MU2 WM2 GH2) as Hgf3.
      assert (MU2' : munch [(A, A + 184)] m1 m2) by (exact (pr_munch_136 m1 m2 MU2)).
      pose proof (pr_inv_head st m1 m2 g (pr_upd g k) Hinv1 MU2' WM2 MI2 FR2 Hgf3 (pr_upd_er g k Her Hm Hk1) Hm
                    (pr_rd_same g (pr_upd g k) st Hrok eq_refl eq_refl) eq_refl) as Hinv3.
      destruct (Hcond m2 MU2 WM2) as [Hb3 Hu3].
      eapply (IH (pr_upd g k) st m2 (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k) (skipn (Z.to_nat k) rest));
        [rewrite pr_zlen_app, Hlb; lia| rewrite pr_zlen_app, Hlb; lia| rewrite pr_zlen_app, Hlb; lia| exact Hinv3| lia|
         exact Hb3| rewrite length_skipn; lia| | unfold pr_upd; cbn [set_pos set_have set_xnext set_x g_x x_pos]; lia|
         exact Hseek| exact Hfd| unfold pr_upd; cbn [set_pos set_have set_xnext set_x g_x x_pos]; lia| exact Hfc].
      replace (Bf + zlen acc + k) with (Bf + zlen (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k))
        by (rewrite pr_zlen_app, Hlb; lia).
      exact Hu3.
Qed.

(** The skip loop's continuation: -1 returns 0 bytes, else the copy loop. *)
Local Notation Ks :=
  (fun (r : G * Z) s' ms' => if snd r =? -1 then evt psegs (Q (fst r, []) s') ms'
                             else implM psegs (gz_read_loop gops gfuel gfuel (fst r) len0 []) s'
                                    (fun x s'' ms'' => evt psegs (Q (pr_fin x) s'') ms'') ms').

(** The skip loop, then the copy loop. *)
Lemma pr_skip : forall n (g : G) (st : St) (m : mem) (bs0 : list byte)
    (ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  pr_inv st m g -> 0 < g_skip g -> Z.of_nat (length bs0) = len0 -> u8arr psegs m Bf bs0 ->
  x_pos (g_x g) + g_skip g + len0 <= gz_used g0 + len0 -> g_fd g = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g) ->
  frm0 fc ->
  implM psegs (gz_skip_loop gops gfuel n g) st Ks
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len0) (wz (g_skip g)) a1 a2 a3 a4 a5 a6 a7
             (wz Bf) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_SKIP) fc None m (seg_rom psegs)).
Proof. rhyps.
  induction n as [|n IH]; intros g st m bs0 ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6
    F fc Hinv Hsk Hbl Hbs Hpos Hfd Hp0 Hfc.
  { cbn [gz_skip_loop]. apply pr_implM_gunr. }
  pose proof (pr_sepA st m g Hinv) as DA.
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pr_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0.
  destruct (pr_nums st m g Hinv) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8).
  destruct (pr_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA63 & Hsrc & Esk & L16).
  subst skip.
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok17 & _ & _ & _ & _ & _ & Ok23 & _).
  pose proof HB as HB'. unfold POS_MAX in HB'.
  assert (Hseek1 : g_seek g = 1) by (rewrite Ok17; destruct (Z.eqb_spec (g_skip g) 0); [lia| reflexivity]).
  assert (Hbs_away : forall m', munch [(A, A + 184)] m m' -> wmono psegs m m' -> u8arr psegs m' Bf bs0).
  { intros m' MU WM. eapply u8arr_transport; [exact Hbs| exact MU| exact WM|]. cbn [disjoint_from]. split; [|exact I].
    unfold GZ_STATE_SIZE in DA. lia. }
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh0|Hh].
  - pose proof Hhead as GH0. rewrite Hh0 in GH0.
    assert (Hend : (g_eof g <> 0 /\ s_ain (g_strm g) = 0) \/ (g_eof g = 0 \/ s_ain (g_strm g) <> 0)) by lia.
    destruct Hend as [[He Eain]|Hne].
    + (* at the end of the input: past = 1, skip = 0, the copy loop *)
      apply pr_skip_end; [exact Hh0| exact He| exact Eain|].
      pose proof Hzs as ZS0. rewrite Eain in ZS0.
      destruct ((g_how g =? GZIP) && (g_err g =? Z_OK)) eqn:Ege; cbv iota.
      * apply andb_true_iff in Ege. destruct Ege as [Ege1 Ege2]. apply Z.eqb_eq in Ege1. apply Z.eqb_eq in Ege2.
        assert (Heof1 : g_eof g = 1) by lia.
        pose proof GH0 as GHe. rewrite Ege2 in GHe.
        eapply implM_evt.
        { eapply grs_eof_err with (A := A);
            first [exact HA0 | exact HAlo | exact Hlo0 | exact GHe | exact ZS0 | exact Ege1 | exact He | lia]. }
        intros ms1 (u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & ->).
        eapply (pr_err PC_GRD_SERR g st m); [exact Hinv| exact Ege1| exact Heof1| exact Eain| exact Hh0| exact Hfc|
                                            unfold PC_GRD_SERR; lia| unfold PC_GRD_SERR; reflexivity|].
        intros g1 st1 m1 v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F1 fc1 Hinv1 Hfc1 Hh1 Hpos1 Heof' Hagree.
        destruct Hpos1 as (P1 & P2 & P3 & P5).
        cbv beta. cbn [fst snd]. replace (0 =? -1) with false by reflexivity. cbv iota.
        pose proof Hinv1 as (_ & _ & FR1 & _ & Her1 & Hm1 & Hrok1 & _).
        destruct (pr_stk st1 m1 g1 Hinv1) as [STK1 MI1].
        destruct (pr_rel st1 m1 g1 Hinv1) as (nxt1 & inp1 & outp1 & skip1 & ni1 & no1 & ti1 & to1 & rst1 & ao1 & q0 & q1 &
          r1 & r2 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1 & Hfile1 & Hgok1 & HA631 & Hsrc1 & Esk1 & _).
        eapply evt_mono.
        { eapply grs_past with (A := A);
            first [exact HA0 | exact HAlo | exact Hlo0 | exact FR1 | exact STK1 | exact Hhead1 | exact MI1 | lia]. }
        intros ms2 (ra2 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y25 & y26 & y27 & y3 & y4 & y5 & y6 &
                    m2 & -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
        assert (MU2' : munch [(A, A + 184)] m1 m2) by (exact (pr_munch_136 m1 m2 MU2)).
        assert (Hgf2 : gzh st1 m2 A (Some (ps_end g1))).
        { refine (pr_rel_hd st1 m1 m2 g1 (ps_end g1) A nxt1 nxt1 inp1 outp1 (g_start g1) skip1 0 ni1 no1 no1 ti1 to1
                    (g_how g1) (g_eof g1) (g_eof g1) (g_past g1) 1 rst1 ao1 ao1 q0 q1 r1 r2 Hfile1 (ps_end_ok g1 Hgok1) HA0
                    HA631 Hfields1 Hmem1 Hz1 Hdisj1 Hrng1 Hsrc1 MU2' WM2 GH2 _
                    (ps_end_fields addr g1 inp1 outp1 nxt1 (g_start g1) skip1 ni1 no1 (g_how g1) (g_eof g1) (g_past g1) rst1
                       ao1 Hfields1 Hm1)
                    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
          change (s_ain (g_strm (ps_end g1))) with (s_ain (g_strm g1)).
          eapply rw_cells_transport; [exact Hzs1| exact MU2| exact WM2|].
          cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
        pose proof (pr_inv_head st1 m1 m2 g1 (ps_end g1) Hinv1 MU2' WM2 MI2 FR2 Hgf2 (ps_end_er g1 Her1) Hm1
                      (pr_rd_same g1 (ps_end g1) st1 Hrok1 eq_refl eq_refl) eq_refl) as Hinv2.
        assert (Hbs1 : u8arr psegs m1 Bf bs0).
        { eapply (GzCall.u8arr_agree psegs); [exact Hbs|]. intros x Hx. apply Hagree. lia. }
        pose proof (pr_sepA st1 m1 g1 Hinv1) as DA1.
        eapply (pr_main gfuel (ps_end g1) st1 m2 [] bs0 len0 Bf 0); [unfold zlen; cbn; lia| unfold zlen; cbn; lia|
          reflexivity| exact Hinv2| lia| unfold gz_bytes; cbn [map]; apply pr_u8arr_nil; lia| exact Hbl| | |
          reflexivity| exact (eq_trans P5 Hfd)| | exact Hfc1].
        -- eapply u8arr_transport; [exact Hbs1| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [|exact I].
           unfold GZ_STATE_SIZE in DA1. lia.
        -- change (x_pos (g_x g1) + len0 <= gz_used g0 + len0). rewrite P1. lia.
        -- change (x_pos (g_x g0) <= x_pos (g_x g1)). rewrite P1. exact Hp0.
      * apply pr_implM_gret. apply evt_done.
        assert (Hnz : g_how g <> 2 \/ g_err g <> 0).
        { apply andb_false_iff in Ege. destruct Ege as [E|E]; apply Z.eqb_neq in E; [left| right]; exact E. }
        eapply evt_mono.
        { eapply grs_eof_skip with (A := A);
            first [exact HA0 | exact HAlo | exact Hlo0 | exact GH0 | exact ZS0 | exact Hnz | exact He | lia]. }
        intros ms1 (u0 & u1 & ->).
        cbv beta. cbn [fst snd]. replace (0 =? -1) with false by reflexivity. cbv iota.
        eapply implM_evt.
        { eapply grs_past with (A := A);
            first [exact HA0 | exact HAlo | exact Hlo0 | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI
                   | lia]. }
        intros ms2 (ra2 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y25 & y26 & y27 & y3 & y4 & y5 & y6 &
                    m2 & -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
        assert (MU2' : munch [(A, A + 184)] m m2) by (exact (pr_munch_136 m m2 MU2)).
        assert (Hgf2 : gzh st m2 A (Some (ps_end g))).
        { refine (pr_rel_hd st m m2 g (ps_end g) A nxt nxt inp outp (g_start g) (g_skip g) 0 ni no no ti to
                    (g_how g) (g_eof g) (g_eof g) (g_past g) 1 rst ao ao pad0 pad1 p1 p2 Hfile (ps_end_ok g Hgok) HA0 HA63
                    Hfields Hmem Hz Hdisj Hrng Hsrc MU2' WM2 GH2 _
                    (ps_end_fields addr g inp outp nxt (g_start g) (g_skip g) ni no (g_how g) (g_eof g) (g_past g) rst ao
                       Hfields Hm)
                    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
          change (s_ain (g_strm (ps_end g))) with (s_ain (g_strm g)).
          eapply rw_cells_transport; [exact Hzs| exact MU2| exact WM2|].
          cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
        pose proof (pr_inv_head st m m2 g (ps_end g) Hinv MU2' WM2 MI2 FR2 Hgf2 (ps_end_er g Her) Hm
                      (pr_rd_same g (ps_end g) st Hrok eq_refl eq_refl) eq_refl) as Hinv2.
        eapply (pr_main gfuel (ps_end g) st m2 [] bs0 len0 Bf 0); [unfold zlen; cbn; lia| unfold zlen; cbn; lia|
          reflexivity| exact Hinv2| lia| unfold gz_bytes; cbn [map]; apply pr_u8arr_nil; lia| exact Hbl|
          exact (Hbs_away m2 MU2' WM2)| unfold ps_end; cbn; lia| reflexivity| exact Hfd| unfold ps_end; cbn; lia|
          exact Hfc].
    + (* gz_fetch *)
      apply pr_skip_fetch; [exact Hh0| exact Hne|].
      eapply implM_evt.
      { destruct (Z.eq_dec (g_eof g) 0) as [He0|He1].
        - rewrite He0 in GH0.
          eapply grs_to_fetch with (A := A); first [exact HA0 | exact HAlo | exact Hlo0 | exact GH0].
        - eapply RReadG.grsg_to_fetch_ok;
            first [exact HA0 | exact HAlo | exact Hlo0 | exact GH0 | exact Hzs | exact He1 | lia]. }
      intros ms1 (b1 & ->).
      pose proof (FETCHC g A Hh0) as FC. unfold gz_contract, call_contract in FC.
      eapply implM_mono.
      { change (wz GZ_FETCH) with (wz (gzio_pc FGz_fetch)).
        eapply FC; [exact Henv| cbv beta; unfold rd_liveG; exact (conj (conj Hgf0 eq_refl) (conj Hm (conj Her Hrok)))|
                    rewrite pr_sp'; lia| exact pr_sp_mod| exact Hfc]. }
      intros [g1 r1] st2 ms2 Hpost. unfold gz_post in Hpost.
      destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
      destruct Hres as [(Ec0 & Hr & Hm1 & Hgf1 & Her1 & Hrok1) [Hpos1 _]].
      cbn [fst snd] in Ec0, Hr, Hm1, Hgf1, Her1, Hrok1, Hpos1.
      rewrite ret_pc_even by (unfold PC_GRD_SFETCH; lia).
      destruct (pr_call_ret st st2 m m2 g g1 Hinv Hfr2 Henv2 Hgf1 Her1 Hm1 Hrok1) as [Hinv2 Hagree].
      assert (Hbs2 : u8arr psegs m2 Bf bs0).
      { eapply (GzCall.u8arr_agree psegs); [exact Hbs|]. intros x Hx. apply Hagree. lia. }
      destruct Hpos1 as (P1 & P2 & P3 & P5).
      subst c0. rewrite pa_gzw_wz. cbv beta. cbn [fst snd].
      destruct (pr_stk st2 m2 g1 Hinv2) as [STK2 MI2]. pose proof Hinv2 as (_ & _ & FR2 & _).
      destruct (pr_nums st2 m2 g1 Hinv2) as (M1 & _).
      destruct (pr_rel st2 m2 g1 Hinv2) as (nxt2 & inp2 & outp2 & skip2 & ni2 & no2 & ti2 & to2 & rst2 & ao2 & q0 & q1 &
        r1' & r2' & Hhead2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsrc2 & Esk2 & _).
      subst skip2.
      (* 0, or -1 with bytes left in [out]: the skip loop again *)
      assert (Hloop : forall r, (r = 0 \/ (r = -1 /\ x_have (g_x g1) <> 0)) ->
                implM psegs (gz_skip_loop gops gfuel n g1) st2 Ks
                  (MS (mkR (wz PC_GRD_SFETCH) (wz (bv_unsigned sp + -112)) gp tp v0 v1 v2 (wz A) (wz len0) (wz r)
                           c1 c2 c3 c4 c5 c6 c7 (wz Bf) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 v3 v4 v5 v6)
                      F2 (wz PC_GRD_SFETCH) fc2 None m2 (seg_rom psegs))).
      { intros r Hr'.
        eapply implM_evt.
        { eapply grs_fetch_loop with (A := A) (r := r) (have := x_have (g_x g1));
            first [exact HA0 | exact HAlo | exact Hlo0 | exact FR2 | exact STK2 | exact Hhead2 | exact Hr' | exact MI2
                   | lia]. }
        intros ms3 (ra3 & y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 &
                    y3 & y4 & y5 & y6 & m3 & -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
        assert (MU3' : munch [(A, A + 184)] m2 m3) by (eapply munch_weaken; [|exact MU3]; intros x _; exact I).
        assert (Hgf3 : gzh st2 m3 A (Some g1)).
        { eapply pfr_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf1| exact Hsrc2| exact MU3| exact WM3|
                                apply Forall_forall; intros iv _; exact I]. }
        pose proof (pr_inv_head st2 m2 m3 g1 g1 Hinv2 MU3' WM3 MI3 FR3 Hgf3 Her1 Hm1 Hrok1 eq_refl) as Hinv3.
        eapply IH; [exact Hinv3| rewrite P3; lia| exact Hbl| | rewrite P1, P3; exact Hpos| exact (eq_trans P5 Hfd)|
                    rewrite P1; exact Hp0| exact Hfc2].
        eapply u8arr_transport; [exact Hbs2| exact MU3| exact WM3| exact I]. }
      destruct Hr as [Er|Er]; subst r1.
      * replace ((0 =? -1) && (x_have (g_x g1) =? 0)) with false by reflexivity. cbv iota.
        replace (g_skip g1 =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite P3; lia). cbv iota.
        exact (Hloop 0 (or_introl eq_refl)).
      * destruct (Z.eq_dec (x_have (g_x g1)) 0) as [E1|E1].
        -- (* -1 with [out] empty: gz_read returns 0 *)
           replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with true by (rewrite E1; reflexivity). cbv iota.
           pose proof Hhead2 as GH2. rewrite E1 in GH2.
           eapply evt_mono; [eapply grs_fetch_m1 with (A := A);
                               first [exact HA0 | exact HAlo | exact Hlo0 | exact FR2 | exact STK2 | exact GH2
                                      | exact MI2 | lia]|].
           intros ms3 (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MU3 & WM3 & MI3 &
                       STK3 & _).
           cbv beta. cbn [fst snd]. replace (-1 =? -1) with true by reflexivity. cbv iota.
           apply evt_done.
           assert (MU3' : munch [(A, A + 184)] m2 m3) by (eapply munch_weaken; [|exact MU3]; intros x _; exact I).
           eapply (pr_exit st2 m2 m3 g1 g1 []); [exact Hinv2| exact MU3'| exact WM3| exact MI3| | exact Her1| exact Hrok1|
                                                 reflexivity| unfold gz_bytes; cbn [map]; apply bytes_at_nil; lia|
                                                 exact Hm1| | unfold zlen; cbn; lia| | exact (eq_trans P5 Hfd)|
                                                 rewrite P1; exact Hp0| exact Hfc2].
           ++ eapply pfr_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf1| exact Hsrc2| exact MU3| exact WM3|
                                    apply Forall_forall; intros iv _; exact I].
           ++ replace (gz_used g1) with (x_pos (g_x g) + g_skip g)
                by (unfold gz_used; rewrite P1, P2, P3, Hseek1; reflexivity). lia.
           ++ exists bs0. split; [exact Hbl|]. eapply u8arr_transport; [exact Hbs2| exact MU3| exact WM3| exact I].
        -- replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with false
             by (symmetry; apply andb_false_iff; right; apply Z.eqb_neq; exact E1).
           cbv iota.
           replace (g_skip g1 =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite P3; lia). cbv iota.
           exact (Hloop (-1) (or_intror (conj eq_refl E1))).
  - (* bytes in [out]: skip in them *)
    apply pr_skip_have; [exact Hh|].
    rewrite pr_skip_have_eq.
    pose proof (pr_er_have g Her Hm Hh) as [Hn0 Hhv].
    assert (Hol : out_live g) by (split; [lia| left; exact Hm]).
    pose proof Hfields as (_ & Fout & Fnxt & _).
    destruct (Fout Hol) as (po & Eout & Eoutp).
    pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
    assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
    { change (In (addr po, addr po + zlen (b_data (g_out g)))
                 ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Eout]. }
    pose proof Hrng as Hrng'. rewrite Forall_forall in Hrng'. pose proof (Hrng' _ Hpo) as Rpo. cbn [fst snd] in Rpo.
    pose proof (Ok23 Hol) as Hlo_out. rewrite Hm, Z.eqb_refl in Hlo_out.
    destruct (Z_le_gt_dec (g_skip g) (x_have (g_x g))) as [Hle|Hgt].
    + (* the skip ends in [out]: the copy loop *)
      assert (Hk1 : 0 < g_skip g <= x_have (g_x g)) by lia.
      assert (Hk2 : g_skip g <= g_skip g) by lia.
      assert (Hk3 : x_pos (g_x g) + g_skip g <= POS_MAX) by (unfold POS_MAX; lia).
      replace (Z.min (g_skip g) (x_have (g_x g))) with (g_skip g) by lia.
      replace (g_skip (ps_upd g (g_skip g)) =? 0) with true
        by (unfold ps_upd; cbn [set_skip14 set_seek set_skip g_skip]; rewrite Z.sub_diag; reflexivity).
      cbv beta iota. cbn [fst snd]. replace (0 =? -1) with false by reflexivity. cbv iota.
      eapply evt_mono.
      { eapply grs_done with (A := A) (have := x_have (g_x g)) (nxt := nxt) (rem := g_skip g);
          first [exact HA0 | exact HAlo | exact Hlo0 | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
      intros ms2 (ra2 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y25 & y26 & y27 & y3 & y4 & y5 & y6 &
                  m2 & -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
      assert (MU2' : munch [(A, A + 184)] m m2) by (exact (pr_munch_136 m m2 MU2)).
      pose proof (ps_upd_fields addr g (g_skip g) inp outp nxt (g_start g) (g_skip g) ni no (g_how g) (g_eof g) (g_past g)
                    rst ao Hfields Hm Hk1) as Hf2.
      rewrite Z.sub_diag in Hf2.
      assert (Hgf2 : gzh st m2 A (Some (ps_upd g (g_skip g)))).
      { refine (pr_rel_hd st m m2 g (ps_upd g (g_skip g)) A nxt (nxt + g_skip g) inp outp (g_start g) (g_skip g) 0 ni no no
                  ti to (g_how g) (g_eof g) (g_eof g) (g_past g) (g_past g) rst ao ao pad0 pad1 p1 p2 Hfile
                  (ps_upd_ok g (g_skip g) Hgok Hhv Hk1 Hk2 Hk3) HA0 HA63
                  Hfields Hmem Hz Hdisj Hrng Hsrc MU2' WM2 GH2 _ Hf2
                  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
        change (s_ain (g_strm (ps_upd g (g_skip g)))) with (s_ain (g_strm g)).
        eapply rw_cells_transport; [exact Hzs| exact MU2| exact WM2|].
        cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
      pose proof (pr_inv_head st m m2 g (ps_upd g (g_skip g)) Hinv MU2' WM2 MI2 FR2 Hgf2
                    (ps_upd_er g (g_skip g) Her Hm Hk1) Hm
                    (pr_rd_same g (ps_upd g (g_skip g)) st Hrok eq_refl eq_refl) eq_refl) as Hinv2.
      eapply (pr_main gfuel (ps_upd g (g_skip g)) st m2 [] bs0 len0 Bf 0); [unfold zlen; cbn; lia| unfold zlen; cbn; lia|
        reflexivity| exact Hinv2| lia| unfold gz_bytes; cbn [map]; apply pr_u8arr_nil; lia| exact Hbl|
        exact (Hbs_away m2 MU2' WM2)| unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos]; lia|
        unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_seek]; rewrite Z.sub_diag; reflexivity|
        exact Hfd| unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos]; lia| exact Hfc].
    + (* all of [out] skipped: the skip loop again *)
      assert (Hk1 : 0 < x_have (g_x g) <= x_have (g_x g)) by lia.
      assert (Hk2 : x_have (g_x g) <= g_skip g) by lia.
      assert (Hk3 : x_pos (g_x g) + x_have (g_x g) <= POS_MAX) by (unfold POS_MAX; lia).
      replace (Z.min (g_skip g) (x_have (g_x g))) with (x_have (g_x g)) by lia.
      replace (g_skip (ps_upd g (x_have (g_x g))) =? 0) with false
        by (unfold ps_upd; cbn [set_skip14 set_seek set_skip g_skip]; symmetry; apply Z.eqb_neq; lia).
      cbv iota.
      eapply implM_evt.
      { eapply grs_more with (A := A) (have := x_have (g_x g)) (nxt := nxt) (rem := g_skip g);
          first [exact HA0 | exact HAlo | exact Hlo0 | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
      intros ms2 (ra2 & y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 &
                  y3 & y4 & y5 & y6 & m2 & -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
      assert (MU2' : munch [(A, A + 184)] m m2) by (exact (pr_munch_136 m m2 MU2)).
      assert (Hgf2 : gzh st m2 A (Some (ps_upd g (x_have (g_x g))))).
      { refine (pr_rel_hd st m m2 g (ps_upd g (x_have (g_x g))) A nxt (nxt + x_have (g_x g)) inp outp (g_start g) (g_skip g)
                  (g_skip g - x_have (g_x g)) ni no no ti to (g_how g) (g_eof g) (g_eof g) (g_past g) (g_past g) rst ao ao
                  pad0 pad1 p1 p2 Hfile (ps_upd_ok g (x_have (g_x g)) Hgok Hhv Hk1 Hk2 Hk3)
                  HA0 HA63 Hfields Hmem Hz Hdisj Hrng Hsrc MU2' WM2 GH2 _
                  (ps_upd_fields addr g (x_have (g_x g)) inp outp nxt (g_start g) (g_skip g) ni no (g_how g) (g_eof g)
                     (g_past g) rst ao Hfields Hm Hk1)
                  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
        change (s_ain (g_strm (ps_upd g (x_have (g_x g))))) with (s_ain (g_strm g)).
        eapply rw_cells_transport; [exact Hzs| exact MU2| exact WM2|].
        cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
      pose proof (pr_inv_head st m m2 g (ps_upd g (x_have (g_x g))) Hinv MU2' WM2 MI2 FR2 Hgf2
                    (ps_upd_er g (x_have (g_x g)) Her Hm Hk1) Hm
                    (pr_rd_same g (ps_upd g (x_have (g_x g))) st Hrok eq_refl eq_refl) eq_refl) as Hinv2.
      eapply IH; [exact Hinv2| unfold ps_upd; cbn [set_skip14 set_seek set_skip g_skip]; lia| exact Hbl|
                  exact (Hbs_away m2 MU2' WM2)|
                  unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos g_skip]; lia|
                  exact Hfd| unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos]; lia|
                  exact Hfc].
Qed.

(** gz_read's entry with [len0 <> 0]: a pending skip (the skip loop), then the copy loop. *)
Lemma pr_entry : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (bs : list byte),
  gzh sE mE A (Some g0) -> gz_erG (Some g0) -> g_mode g0 = GZ_READ -> rd_okG rd_file (Some g0) sE ->
  client c sE sp Bf len0 -> Z.of_nat (length bs) = len0 -> u8arr psegs mE Bf bs -> gz_room (Some g0) len0 ->
  frm0 fc ->
  implM psegs (gz_skip_pending gops gfuel g0) sE Ks
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz Bf) (wz len0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GZ_RD) fc None mE (seg_rom psegs)).
Proof. rhyps.
  intros t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc bs Hgf Her Hm Hrok Hcl Hbl Hbs Hroom Hfc. laws.
  pose proof HenvE as HenvE'.
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g0 eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  assert (Hsrc : s_ain (g_strm g0) <> 0 -> exists off, s_src (g_strm g0) = SrcIn off).
  { intros N. destruct (Her g0 eq_refl Hm) as (_ & _ & _ & _ & _ & _ & E7 & _). destruct (E7 N) as (off & E & _).
    exists off. exact E. }
  pose proof Hfields as (_ & _ & _ & _ & _ & Esk & _). subst skip.
  pose proof Hgok as (Ok1 & _ & Ok3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & Ok17 & _).
  unfold POS_MAX in Ok3.
  pose proof (gz_room_ok g0 len0 Hgok Hroom) as Hroom'. unfold POS_MAX in Hroom'.
  pose proof (Lstk _ _ _ _ _ _ _ HenvE') as STK. pose proof (Lmi _ _ _ _ _ _ _ HenvE') as MI.
  pose proof (law_below _ _ _ _ _ _ _ HenvE') as Hbelow.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in Hbelow.
  (* the frame push: the invariant at the frame's sp, the buffer untouched *)
  assert (Hpush : forall m1, munch [(lo, bv_unsigned sp)] mE m1 -> wmono psegs mE m1 -> mem_inv psegs m1 ->
            grd_frame m1 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> pr_inv sE m1 g0 /\ u8arr psegs m1 Bf bs).
  { intros m1 MU WM MI1 FR1.
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g0))) mE m1).
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    assert (Hfl : frame c sE sE mE m1 sp [(Bf, Bf + len0)]).
    { apply (Lloc c sE mE m1 sp [(Bf, Bf + len0)] lo MU WM). do 3 eexists. split; [exact HenvE'| lia]. }
    assert (Hpl : lo <= bv_unsigned (wz (bv_unsigned sp + -112)) <= bv_unsigned sp) by (rewrite pr_sp'; lia).
    split.
    - refine (conj _ (conj Hfl (conj FR1 (conj _ (conj Her (conj Hm (conj Hrok Hcl))))))).
      + exact (Lpush c sE mE m1 _ sp (wz (bv_unsigned sp + -112)) tp lo HenvE' Hpl MU' WM MI1).
      + eapply pfr_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Hsrc| exact MU| exact WM|].
        eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
        split; [lia| exact I].
    - eapply u8arr_transport; [exact Hbs| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I]. }
  destruct (Z.eq_dec (g_skip g0) 0) as [Ek0|Ek].
  - (* no skip pending: the copy loop *)
    assert (Es0 : g_seek g0 = 0) by (rewrite Ok17, Ek0; reflexivity).
    unfold gz_skip_pending. rewrite Ek0. cbn [negb Z.eqb].
    apply pr_implM_gret. cbv beta. cbn [fst snd]. replace (0 =? -1) with false by reflexivity. cbv iota.
    pose proof Hhead as GH0. rewrite Ek0 in GH0.
    eapply evt_mono.
    { eapply grd_noskip with (A := A) (have := x_have (g_x g0)) (nxt := nxt) (len := len0) (buf := Bf);
        first [exact HA0 | exact HAlo | exact Hlo0 | exact STK | exact GH0 | exact MI | lia]. }
    intros ms1 H1.
    destruct H1 as (ra1 & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y20 & y25 & y26 & y27 & u3 & u4 & u5 & u6 &
                    m1 & -> & FR1 & STK1 & _ & MU1 & WM1 & MI1).
    destruct (Hpush m1 MU1 WM1 MI1 FR1) as [Hinv1 Hbs1].
    eapply (pr_main gfuel g0 sE m1 [] bs len0 Bf 0); [unfold zlen; cbn; lia| unfold zlen; cbn; lia| reflexivity|
      exact Hinv1| lia| unfold gz_bytes; cbn [map]; apply pr_u8arr_nil; lia| exact Hbl| exact Hbs1|
      rewrite (gz_used_ok g0 Hgok), Ek0; lia| exact Es0| reflexivity| lia| exact Hfc].
  - (* a skip pending: the skip loop *)
    unfold gz_skip_pending, gz_skip.
    replace (negb (g_skip g0 =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Ek); reflexivity). cbv iota.
    apply pr_implM_of_evt.
    eapply evt_mono.
    { eapply grd_toskip with (A := A) (have := x_have (g_x g0)) (nxt := nxt) (len := len0) (buf := Bf);
        first [exact HA0 | exact HAlo | exact Hlo0 | exact STK | exact Hhead | exact MI | lia]. }
    intros ms1 (ra1 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 &
                u3 & u4 & u5 & u6 & m1 & -> & FR1 & STK1 & _ & MU1 & WM1 & MI1).
    destruct (Hpush m1 MU1 WM1 MI1 FR1) as [Hinv1 Hbs1].
    eapply (pr_skip gfuel g0 sE m1 bs); [exact Hinv1| lia| exact Hbl| exact Hbs1|
      rewrite (gz_used_ok g0 Hgok); lia| reflexivity| lia| exact Hfc].
Qed.

End Paths.

(* ------------------------------------------------------------------------- *)
(* gz_read's contract                                                        *)
(* ------------------------------------------------------------------------- *)

(** At the walk's context, from the direct COPY arm's statement ([GzR.PReadGK.copy_arm_stmt]; GzR/PReadGC proves
    it). *)
Theorem gz_read_ok14 : forall {St ptr DS IS Cl : Type} {X : @RCtx St ptr DS IS Cl}, copy_arm_stmt ->
  gz_read_stmtG14 psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_file.
Proof.
  intros St ptr DS IS Cl X CARM.
  unfold gz_read_stmtG14, gz_contract, call_contract. intros g file Bf len Hlen Hroom Himg.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (Hlive & Ha1 & Ha2 & HBf0 & HBf63 & Hcl & bs & Hbl & Hbs).
  destruct Hlive as ([Hf Ha0] & Hmode & Her & Hrok).
  subst a1 a2. laws.
  change (wz (gzio_pc FGz_read)) with (wz GZ_RD).
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (owned dblocks iblocks (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  pose proof (client_stack c s m _ sp tp lo Bf len Henv Hcl) as HBfs.
  pose proof Hs128 as Hs128'.
  assert (Hsrc : s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off).
  { intros N. destruct (Her g eq_refl Hmode) as (_ & _ & _ & _ & _ & _ & E7 & _). destruct (E7 N) as (off & E & _).
    exists off. exact E. }
  destruct (Z.eq_dec len 0) as [E0|Hl0].
  - (* len = 0: 0 at once *)
    rewrite E0. unfold gz_read. replace (0 =? 0) with true by reflexivity. cbv iota. apply pr_implM_gret.
    pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
    eapply evt_mono; [eapply grd_len0; first [exact Hnz | exact HAlo | exact Hlo0 | exact STK | exact MI | lia]|].
    intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & STK' & _).
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (owned dblocks iblocks (Some g))) m m').
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    destruct (Lown c s m m' _ sp tp lo Henv MU' WM MI') as [Henv' Hfr'].
    assert (Hgf' : gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m' (addr (g_self g)) (Some g)).
    { eapply pfr_gzf_away; [exact zrd_frame| exact zri_frame| exact Hf0| exact Hsrc| exact MU| exact WM|].
      eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
      split; [lia| exact I]. }
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv'|].
    split; [exact (Lmono c s s m m' sp sp [] _ Hfr' (Z.le_refl _) (fun x _ => I))|].
    split; [apply keeps_nil|].
    cbn [fst snd]. split; [reflexivity|]. split.
    + unfold rd_afterG. exact (conj Hgf' (conj Her Hrok)).
    + split; [unfold gz_bytes; cbn [map]; apply bytes_at_nil; lia|]. split; [exact Hmode| split; [lia|]].
      split; [unfold zlen; cbn; lia|].
      split; [exists []; split; [reflexivity| apply pr_u8arr_nil; lia]| split; [reflexivity| lia]].
  - apply pr_model_read; [exact Hl0|].
    assert (Hlen' : 0 < len < 2 ^ 31) by lia.
    assert (HBfs' : Bf + len <= lo \/ bv_unsigned sp <= Bf) by lia.
    assert (HB1 : gz_used g + len <= POS_MAX) by exact (Hroom g eq_refl).
    pose (R := @Build_RRun St ptr DS IS Cl X ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g
                 (addr (g_self g)) Bf len Henv Hlo Hsp Hlo0 Hsp63 HAlo Hnz HBf0 HBf63 Hlen' HBfs' Himg HB1).
    exact (@pr_entry St ptr DS IS Cl X R (CARM St ptr DS IS Cl X R) t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc bs
             Hf0 Her Hmode Hrok Hcl Hbl Hbs Hroom Hfc).
Qed.

Section ReadTop.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
(** 1.4's gz_read keeps ra and s0 .. s11: a 112-byte frame. *)
Hypothesis Hs128 : 128 <= stack_of FGz_read.
Hypothesis Hsf : 112 + stack_of FGz_fetch <= stack_of FGz_read.
Hypothesis Hsg : 112 + stack_of FGz_error <= stack_of FGz_read.
Hypothesis Hsd : 112 + stack_of FGz_decomp <= stack_of FGz_read.
Variables (read_stack strerror_stack : Z).
Hypothesis Hsr : 112 + read_stack <= stack_of FGz_read.
Hypothesis Hss : 112 + strerror_stack <= stack_of FGz_read.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_file : St -> Z -> Prop.
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x5f000 <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis zrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
Hypothesis zri_keeps : forall m m' S i, zri m S i ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.
(** A call keeps the fd reading its file. *)
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_file s fd -> rd_file s' fd.
(** The caller's buffer across calls, below gz_read's frame, and each slice of it. *)
Hypothesis CLAWS : client_laws env frame client.
Hypothesis CLSP : law_client_sp client.
Hypothesis CLSUB : forall c s sp E n E' n', client c s sp E n -> E <= E' -> 0 <= n' -> E' + n' <= E + n ->
  client c s sp E' n'.
(** The callees at zlib 1.4: gz_fetch, gz_decomp into the caller's buffer. *)
Hypothesis FETCHC :
  gz_fetch_stmtG14 psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_file.
Hypothesis DECOMPC :
  PDecompGS.gz_decomp_half14 psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
    env frame client rd_file true.
(** read, the errno cell (1.4's gz_load stores errno = 0 and reads it back after a failed read), strerror, gz_error. *)
Variable errno_at : St -> mem -> Z -> Prop.
Hypothesis READ : read_spec psegs gops read_stack addr env frame client rd_file errno_at.
Hypothesis law_errno_cell : errno_cell_law addr env.
Hypothesis law_errno : errno_write_law addr env frame.
Hypothesis law_errno_at : errno_at_law env errno_at.
Hypothesis STRERR : strerror_spec psegs gops strerror_stack env frame.
Hypothesis GZERR : gz_error_stmt psegs gops gzio_pc stack_of addr env frame.
(** The direct COPY arm (GzR/PReadGC). *)
Hypothesis COPYARM : copy_arm_stmt.

(** gz_read's contract at zlib 1.4 on the plain image. *)
Theorem gz_read_okG14 :
  gz_read_stmtG14 psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_file.
Proof.
  exact (@gz_read_ok14 St ptr DS IS Cl
           (@Build_RCtx St ptr DS IS Cl gops gret_mret gbind_mbind gunr_munr gfuel stack_of Hs128 Hsf Hsg Hsd read_stack
              strerror_stack Hsr Hss addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client rd_file LAWS
              law_img law_below zrd_frame zri_frame zrd_keeps zri_keeps rd_frame CLAWS CLSP CLSUB FETCHC DECOMPC errno_at
              READ law_errno_cell law_errno law_errno_at STRERR GZERR)
           COPYARM).
Qed.

End ReadTop.
