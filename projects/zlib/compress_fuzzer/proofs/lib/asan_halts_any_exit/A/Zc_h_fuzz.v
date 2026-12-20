                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* reloc_lits: moved to the unpatched link (asan) *)

(* Modified by Theorem Labs, 2026-12. Share the output buffer and length proof. *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.Contracts.Stream Require Codec.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim Canon Stdio ZApi ZHarness ZInst ZApiC ZHarnessC ZInstC.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require Import TargetSafeR NoCkExit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow R_unwind_chain RT_iface D_iface D_defs D_kit D_clx D_libiface L_libA I_lift I_lkit
  HandoffImage Zlib_iface Zh_kit Zc_iface Zc_h_fwalk Zc_h_fwalk2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation za := the_zapiC.

Lemma to_bytes_unsignedC : forall bs : list byte, to_bytes (map bv_unsigned bs) = bs.
Proof.
  intros bs. unfold to_bytes. rewrite map_map. rewrite <- (map_id bs) at 2. apply map_ext. intros b. apply bv_eq.
  rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.
Lemma Z_to_bv8_unsigned : forall b : byte, Z_to_bv 8 (bv_unsigned b) = b.
Proof. intros b. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.
Lemma to_bytes_zerosC : forall k, to_bytes (zrepeat 0 k) = repeat z8 (Z.to_nat k).
Proof. intros k. unfold to_bytes, zrepeat. apply map_repeat. Qed.
Lemma unsigned_bytesC : forall bs : list byte, Forall (fun c => 0 <= c < 256) (map bv_unsigned bs).
Proof. intros bs. apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as (b & <- & _). pose proof (bv_unsigned_in_range 8 b) as R. change (bv_modulus 8) with 256 in R. exact R. Qed.
Lemma to_bytes_lengthC : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.
Lemma to_bytes_appC : forall l1 l2, to_bytes (l1 ++ l2) = to_bytes l1 ++ to_bytes l2.
Proof. intros. unfold to_bytes. apply map_app. Qed.

Lemma to_bytes_injC : forall a b, Forall (fun c => 0 <= c < 256) a -> Forall (fun c => 0 <= c < 256) b -> to_bytes a = to_bytes b -> a = b.
Proof.
  induction a as [|x a IH]; intros b Fa Fb E; destruct b as [|y b]; cbn in E; try discriminate; [reflexivity|].
  pose proof (f_equal (hd (Z_to_bv 8 0)) E) as E1. pose proof (f_equal (@tl byte) E) as E2. cbn [hd tl] in E1, E2.
  inversion Fa; inversion Fb; subst. f_equal; [| exact (IH b ltac:(assumption) ltac:(assumption) E2)].
  apply (f_equal bv_unsigned) in E1. rewrite !Z_to_bv_unsigned in E1. unfold bv_wrap in E1. change (bv_modulus 8) with 256 in E1.
  rewrite !Z.mod_small in E1 by lia. exact E1.
Qed.
Lemma to_bytes_norm8 : forall l, to_bytes (norm8 l) = to_bytes l.
Proof.
  intros l. unfold to_bytes, norm8. rewrite map_map. apply map_ext. intros x. apply Z_to_bv8_mod. change (2^8) with 256. rewrite Z.mod_mod by lia. reflexivity.
Qed.
Lemma Forall_skipn' : forall (P : Z -> Prop) k (l : list Z), Forall P l -> Forall P (skipn k l).
Proof. intros P k. induction k as [|k IH]; intros l H; [exact H|]. destruct l as [|x l]; [constructor|]. cbn. apply IH. inversion H; assumption. Qed.

Lemma upd_nat_appC : forall (pre post : list Z) x b, upd_nat (pre ++ x :: post) (length pre) b = pre ++ b :: post.
Proof. induction pre as [|a pre IH]; intros post x b; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.
Lemma zstore_splitC : forall (bs pre post : list Z), (length bs <= length post)%nat ->
  zstore (pre ++ post) (Z.of_nat (length pre)) bs = pre ++ bs ++ skipn (length bs) post.
Proof.
  induction bs as [|b bs IH]; intros pre post HL; cbn; [reflexivity|].
  destruct post as [|x post]; [cbn in HL; lia|]. cbn in HL.
  unfold zupd. replace (Z.of_nat (length pre) <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  rewrite Nat2Z.id, upd_nat_appC.
  replace (pre ++ b :: post) with ((pre ++ [b]) ++ post) by (rewrite <- app_assoc; reflexivity).
  replace (Z.of_nat (length pre) + 1) with (Z.of_nat (length (pre ++ [b]))) by (rewrite length_app; cbn; lia).
  rewrite IH by lia. rewrite <- app_assoc. reflexivity.
Qed.
Lemma zstore_zrepeat0C : forall (bs : list Z) k, zlength bs <= k -> zstore (zrepeat 0 k) 0 bs = bs ++ zrepeat 0 (k - zlength bs).
Proof.
  intros bs k Hk. assert (B0 : 0 <= zlength bs) by (unfold zlength; lia).
  pose proof (zstore_splitC bs [] (zrepeat 0 k) ltac:(unfold zrepeat; rewrite repeat_length; unfold zlength in *; lia)) as E.
  cbn [app length Z.of_nat] in E. rewrite E. f_equal. unfold zrepeat.
  replace (Z.to_nat k) with (length bs + Z.to_nat (k - zlength bs))%nat by (unfold zlength in *; lia).
  rewrite repeat_app, skipn_app, skipn_all2 by (rewrite repeat_length; lia). rewrite repeat_length, Nat.sub_diag. reflexivity.
Qed.
Lemma zstore_length_nat : forall (bs buf : list Z) o, length (zstore buf o bs) = length buf.
Proof. intros bs buf o. pose proof (zstore_length bs buf o) as L. unfold zlength in L. lia. Qed.

Lemma bufC_zstore : forall (uout : list Z) k, zlength uout <= k -> bufC uout k = zstore (zrepeat 0 k) 0 uout.
Proof.
  intros uout k Hk. assert (B0 : 0 <= zlength uout) by (unfold zlength; lia). unfold bufC. rewrite (zstore_zrepeat0C uout k Hk).
  apply firstn_all2. rewrite length_app. unfold zrepeat. rewrite repeat_length. unfold zlength in *. lia.
Qed.

Lemma live_remove_consC : forall p e l, live_remove p (e :: l) = if fst e =? p then live_remove p l else e :: live_remove p l.
Proof. intros p e l. unfold live_remove. cbn. destruct (fst e =? p); cbn; reflexivity. Qed.
Lemma live_remove_idC : forall p l, (forall q k, In (q, k) l -> q <> p) -> live_remove p l = l.
Proof.
  induction l as [|[q k] l IH]; intros H; [reflexivity|]. rewrite live_remove_consC. cbn [fst].
  destruct (Z.eqb_spec q p) as [E|E]; [exfalso; exact (H q k (or_introl eq_refl) E)|]. f_equal. apply IH. intros q' k' Hin. apply (H q' k'). right. exact Hin.
Qed.
Lemma live_remove_midC : forall p n l1 l2, (forall q k, In (q, k) (l1 ++ l2) -> q <> p) -> live_remove p (l1 ++ (p, n) :: l2) = l1 ++ l2.
Proof.
  induction l1 as [|[q k] l1 IH]; intros l2 H.
  - cbn [app] in *. rewrite live_remove_consC. cbn [fst]. rewrite Z.eqb_refl. apply live_remove_idC. exact H.
  - cbn [app] in *. rewrite live_remove_consC. cbn [fst]. destruct (Z.eqb_spec q p) as [E|E]; [exfalso; exact (H q k (or_introl eq_refl) E)|].
    f_equal. apply IH. intros q' k' Hin. apply (H q' k'). right. exact Hin.
Qed.
Lemma outside_app_lC : forall W1 W2 x, outside (W1 ++ W2) x -> outside W1 x.
Proof. induction W1 as [|[lo hi] W1 IH]; intros W2 x H; [exact I|]. cbn [app outside] in *. split; [exact (proj1 H)| exact (IH _ _ (proj2 H))]. Qed.

Lemma LIB_A_statC : forall m m', LIB_A m ->
  agree_on (fun x => client_static x /\ ~ (ZHC_DATA_A <= x < ZHC_DATA_A + 8) /\ ~ (ZHC_DATALEN_A <= x < ZHC_DATALEN_A + 8)) m m' -> LIB_A m'.
Proof.
  intros m m' H AG. unfold LIB_A, ZHC_DATA_A, ZHC_DATALEN_A in *. rewrite Forall_forall in *. intros p Hp. specialize (H p Hp).
  apply (ro_cells_agree asegs m m' _ _ H). intros x Hx. apply AG.
  unfold LIB_RO_CELLS in Hp. cbn [In] in Hp.
  destruct Hp as [Hp|[Hp|[Hp|[Hp|[Hp|[]]]]]]; subst p; cbn [fst snd] in Hx.
  - change (Z.of_nat (cells_size LIBC_configuration_table)) with 160 in Hx. split; [apply client_static_intro; lia| lia].
  - change (Z.of_nat (cells_size LIBC_z_errmsg)) with 80 in Hx. split; [apply client_static_intro; lia| lia].
  - change (Z.of_nat (cells_size LIBC_static_l_desc)) with 32 in Hx. split; [apply client_static_intro; lia| lia].
  - change (Z.of_nat (cells_size LIBC_static_d_desc)) with 32 in Hx. split; [apply client_static_intro; lia| lia].
  - change (Z.of_nat (cells_size LIBC_static_bl_desc)) with 32 in Hx. split; [apply client_static_intro; lia| lia].
Qed.

Lemma seg_rw_dataC : seg_rw_ok asegs ZHC_DATA_A 8 = true. Proof. vm_compute. reflexivity. Qed.
Lemma seg_rw_datalenC : seg_rw_ok asegs ZHC_DATALEN_A 8 = true. Proof. vm_compute. reflexivity. Qed.
Lemma zhc_cell_rw : forall a (m : mem), seg_rw_ok asegs a 8 = true -> exists v, rw_cells asegs m a [C8 v].
Proof.
  intros a m H. destruct (seg_rw_ok_sound asegs a 8 H m) as [W S].
  destruct (stk_bytes asegs m a 8 S) as (bs & Hl & Hb). destruct (cells_c8_of asegs m a bs Hl Hb) as (v & Hv).
  exists v. split; [exact Hv| exact W].
Qed.

Lemma harness_exitC_run : forall (d : list Z) out tout rc uout ulen rc2,
  ZC_MIN <= zlength d <= ZC_MAX -> Forall (fun b => 0 <= b < 256) d ->
  c2_pure za (zc_bound za (zlength d - 3)) (zdrop 3 d) (sel_level d) = Some (out, tout, rc) ->
  u2_pure za (zlength d - 3) (norm8 out) = Some (uout, ulen, rc2) ->
  u2_pure za (zc_bound za (zlength d - 3)) (zhdr_bytes (sel_cm d) (sel_flags d) ++ zdrop 3 d) <> None ->
  harness_exitC za d
  = (if negb (zlength d - 3 =? ulen) then Some (ck_msg CK1)
     else if negb (zlist_eqb (zdrop 3 d) (norm8 (bufC uout (zlength d - 3)))) then Some (ck_msg CK2) else None).
Proof.
  intros d out tout rc uout ulen rc2 HR FB HC HU HD. unfold harness_exitC, harness_outC.
  replace ((zlength d <? ZC_MIN) || (ZC_MAX <? zlength d)) with false by (symmetry; apply orb_false_iff; split; apply Z.ltb_ge; lia).
  rewrite (norm8_id d FB). unfold check_level_pure. rewrite HC, HU.
  destruct (negb (zlength d - 3 =? ulen)); [reflexivity|].
  destruct (negb (zlist_eqb (zdrop 3 d) (norm8 (bufC uout (zlength d - 3))))); [reflexivity|].
  unfold check_decompress_pure. destruct (u2_pure za (zc_bound za (zlength d - 3)) (zhdr_bytes (sel_cm d) (sel_flags d) ++ zdrop 3 d)); [reflexivity| exfalso; exact (HD eq_refl)].
Qed.

Definition zhold (P : Prop) : Prop := P.
Ltac zwrap H := lazymatch type of H with ?T => change T with (zhold T) in H end.

Section FZ.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (OUT_rep : stdout_st -> mem -> Prop) (ERR_rep : mem -> Prop) (IO_FP : list (Z * Z)).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis C2 : rcompress2_cpsA RT.
Hypothesis UNC : runcompress_cpsA RT.
Hypothesis NEEDS : zc_needs RT.
Hypothesis CBD : compressBound_stmtA.

Variables (F0 : list (word * FdEntry)) (fs0 : Fs) (gp : word).
Variables (usp spa lo Fr sp00 D n : Z) (bs : list byte) (live0 : list (Z * Z)) (m0 : mem).

Variables (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word).
Local Notation PMc := (PMfd F0 fs0).

Hypothesis G_low : sp00 - STACK_WIN <= lo.
Hypothesis G_room : lo + FUZZ_STACK <= usp.
Hypothesis G_top : usp + 16 <= USTACK_TOP.
Hypothesis G_sp0 : usp <= sp00.
Hypothesis G_sp0w : 0x7fff80000000 <= sp00 <= USTACK_TOP.
Hypothesis G_usp16 : usp mod 16 = 0.
Hypothesis G_spa : usp + -208 <= spa <= usp + -192.
Hypothesis G_spa32 : spa mod 32 = 0.
Hypothesis G_F64 : Fr mod 64 = 0.
Hypothesis G_Fseg : SEGTOP_A <= Fr.
Hypothesis G_Fhi : Fr + 128 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr.
Hypothesis G_Flo : Fr + 128 <= lo.
Hypothesis G_n : ZC_MIN <= n <= ZC_MAX.
Hypothesis G_bs : Z.of_nat (length bs) = n.
Hypothesis G_D : 0 < D.
Hypothesis G_c0 : fp_stop usp (bv_unsigned c0).
Hypothesis G_ra : cra = wz e_fuzz_ret.

Hypothesis G_BS : bytes_at asegs m0 D bs.
Hypothesis G_LIB : LIB_A m0.
Hypothesis G_ERR : ERR_rep m0.
Hypothesis G_SSP : io_ssp m0.

Definition apart (q k : Z) : Prop :=
  0 < q /\ q + k <= lo /\ (q + k <= 0x10000 \/ SEGTOP_A <= q) /\ (Fr + 128 <= q \/ q + k <= Fr) /\ (q + k <= shad Fr \/ shad Fr + 16 <= q).
Hypothesis G_live0 : forall q k, In (q, k) live0 -> apart q k /\ 0 < k.
Hypothesis G_pay : exists p k, In (p, k) live0 /\ p <= D /\ D + n <= p + k.

Variable C0 : Z.
Hypothesis G_C0 : FUZZ_COST <= C0.
Collection ALLG := AF ERR_loc OUT_loc IO_img C2 UNC NEEDS CBD G_low G_room G_top G_sp0 G_sp0w G_usp16 G_spa G_spa32 G_F64 G_Fseg G_Fhi G_Flo G_n G_bs G_D G_c0 G_ra G_BS G_LIB G_ERR G_SSP G_live0 G_pay G_C0.

Local Ltac ul := cbv beta; unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, FUZZ_STACK, ZHC_WRAP_STACK, ZA_STACK, ZC_MIN, ZC_MAX, ZHC_DATA_A, ZHC_DATALEN_A in *; lia.

Definition d8 : list Z := map bv_unsigned bs.
Definition datz : list Z := zdrop 3 d8.
Definition n3 : Z := n + -3.
Definition cl : Z := zc_bound za n3.
Definition b0 : Z := znth d8 0.
Definition b1 : Z := znth d8 1.
Definition b2 : Z := znth d8 2.
Definition cmz : Z := if b1 mod 5 =? 4 then 8 else b1 mod 5.

Lemma G_NR : 7 <= n3 <= ZC_MAX - 3. Proof. unfold n3. ul. Qed.
Lemma d8_len : zlength d8 = n. Proof. unfold d8, zlength. rewrite length_map. exact G_bs. Qed.
Lemma d8_bytes : Forall (fun c => 0 <= c < 256) d8. Proof. exact (unsigned_bytesC bs). Qed.
Lemma datz_bytes : Forall (fun c => 0 <= c < 256) datz. Proof. unfold datz, zdrop. apply Forall_skipn'. exact d8_bytes. Qed.
Lemma datz_len : zlength datz = n3.
Proof. unfold datz, zdrop, n3, zlength. rewrite length_skipn. pose proof d8_len as L. unfold zlength in L. pose proof G_n. unfold ZC_MIN in *. lia. Qed.
Lemma to_bytes_datz : to_bytes datz = skipn 3 bs.
Proof. unfold datz, zdrop, d8. change (Z.to_nat 3) with 3%nat. rewrite skipn_map. apply to_bytes_unsignedC. Qed.
Lemma CLR : n3 < cl <= ZC_MAX + 328.
Proof.
  pose proof G_NR as NR. unfold cl. pose proof (zo_boundC za the_zapiC_ok n3 ltac:(unfold ZC_MAX in *; lia)) as B.
  rewrite (zc_bound_eqn n3) by lia. rewrite (zc_bound_eqn n3) in B by lia. unfold ZC_MAX in *. Z.div_mod_to_equations. lia.
Qed.
Lemma CLTOP : cl <= zc_bound za (ZC_MAX - 3) /\ zc_bound za (ZC_MAX - 3) = ZC_MAX + 328 /\ cl <= zc_bound za ZC_MAX.
Proof.
  pose proof G_NR as NR. unfold cl. rewrite (zc_bound_eqn n3) by lia. rewrite (zc_bound_eqn (ZC_MAX - 3)) by (unfold ZC_MAX; lia).
  rewrite (zc_bound_eqn ZC_MAX) by (unfold ZC_MAX; lia). unfold ZC_MAX in *. Z.div_mod_to_equations. lia.
Qed.
Lemma b_range : 0 <= b0 < 256 /\ 0 <= b1 < 256 /\ 0 <= b2 < 256.
Proof.
  pose proof d8_bytes as FB. rewrite Forall_forall in FB. pose proof d8_len as L. pose proof G_n as GN. unfold ZC_MIN in GN.
  split; [| split]; apply FB; apply znth_range; lia.
Qed.
Lemma bs_bytes3 : exists r, bs = Z_to_bv 8 b0 :: Z_to_bv 8 b1 :: Z_to_bv 8 b2 :: r /\ r = skipn 3 bs.
Proof.
  pose proof G_bs as L. pose proof G_n as GN. unfold ZC_MIN in GN.
  unfold b0, b1, b2, d8.
  destruct bs as [|x0 [|x1 [|x2 r]]]; cbn in L; try lia. exists r. split; [| reflexivity].
  cbn [map znth Z.ltb Z.to_nat nth Pos.to_nat Pos.iter_op Nat.add].
  rewrite !Z_to_bv8_unsigned. reflexivity.
Qed.
Lemma sel_eqs : sel_level d8 = b0 mod 10 /\ sel_cm d8 = cmz /\ sel_flags d8 = Z.land b2 32.
Proof. unfold sel_level, sel_cm, sel_flags, cmz, b0, b1, b2. split; [reflexivity| split; reflexivity]. Qed.
Lemma cmz_range : 0 <= cmz <= 8.
Proof. unfold cmz. pose proof (Z.mod_pos_bound b1 5 ltac:(lia)). destruct (b1 mod 5 =? 4); lia. Qed.

Lemma SEPH : Fr + 128 <= shad Fr \/ shad Fr + 16 <= Fr.
Proof. unfold shad, SHB, SEGTOP_A in *. Z.div_mod_to_equations. lia. Qed.
Lemma SHLO : shad Fr + 16 <= lo.
Proof. unfold shad, SHB, SEGTOP_A, STACK_WIN in *. Z.div_mod_to_equations. lia. Qed.
Lemma W_F0 : 0x61a000 <= Fr. Proof. unfold SEGTOP_A in *. lia. Qed.
Lemma W_FH : Fr + 128 < 2^47. Proof. ul. Qed.
Lemma W_SPA : 0x7fff7f800000 <= spa < 2^63. Proof. ul. Qed.
Lemma W_USP : 0 <= usp < 2^63. Proof. ul. Qed.
Lemma W_SEPS : Fr + 128 <= spa. Proof. ul. Qed.
Lemma W_SPU : spa + 208 <= usp + 16. Proof. ul. Qed.
Lemma W_D : 0 < D /\ D + n <= lo /\ D + 3 < 2^47.
Proof. destruct G_pay as (p & k & Hin & H1 & H2). destruct (G_live0 p k Hin) as ((A0 & A1 & _) & _). pose proof G_n. ul. Qed.

Definition CP (x : Z) : Prop := aclient live0 [] usp x /\ outside (LIB_FP ++ IO_FP) x.
Definition STAT (x : Z) : Prop := client_static x /\ ~ (ZHC_DATA_A <= x < ZHC_DATA_A + 8) /\ ~ (ZHC_DATALEN_A <= x < ZHC_DATALEN_A + 8).
Definition CPX (x : Z) : Prop := CP x \/ STAT x.

Lemma NLIB : forall x, outside LIB_FP x -> ~ (ZHC_DATA_A <= x < ZHC_DATA_A + 8) /\ ~ (ZHC_DATALEN_A <= x < ZHC_DATALEN_A + 8).
Proof.
  intros x OL. pose proof (not_in_ranges_of_outside _ _ OL) as NL. unfold ZHC_DATA_A, ZHC_DATALEN_A.
  split; intros Hin; apply NL; [exists 0x5f6f80, 0x5f6f88| exists 0x5f6fa0, 0x5f6fa8];
    (split; [unfold LIB_FP; first [do 5 right; left; reflexivity| do 6 right; left; reflexivity]| lia]).
Qed.
Lemma IO_stat : forall x, in_ranges IO_FP x -> STAT x.
Proof. intros x Hx. destruct (IO_img x Hx) as (CS & _ & OL). split; [exact CS| exact (NLIB x OL)]. Qed.
Lemma cpx_not_statics : forall x, CPX x -> ~ (ZHC_DATA_A <= x < ZHC_DATA_A + 8) /\ ~ (ZHC_DATALEN_A <= x < ZHC_DATALEN_A + 8).
Proof. intros x [[_ Ho]|(_ & H1 & H2)]; [exact (NLIB x (outside_app_lC _ _ _ Ho))| exact (conj H1 H2)]. Qed.
Lemma cpx_not_stack : forall x, CPX x -> ~ (lo <= x < usp).
Proof.
  intros x [[Ha _]|(Hs & _)].
  - destruct Ha as [H|[H|[(p & k & Hin & H)|[(f & k & [] & _)|(f & k & [] & _)]]]]; [lia| pose proof (client_static_range x H); ul|].
    destruct (G_live0 p k Hin) as ((_ & A1 & _) & _). lia.
  - pose proof (client_static_range x Hs). ul.
Qed.
Lemma cpx_not_frame : forall x, CPX x -> ~ (Fr <= x < Fr + 128) /\ ~ (shad Fr <= x < shad Fr + 16).
Proof.
  intros x [[Ha _]|(Hs & _)].
  - destruct Ha as [H|[H|[(p & k & Hin & H)|[(f & k & [] & _)|(f & k & [] & _)]]]].
    + pose proof SHLO. ul.
    + pose proof (client_static_range x H). unfold shad, SHB, SEGTOP_A in *. lia.
    + destruct (G_live0 p k Hin) as ((_ & _ & _ & A3 & A4) & _). lia.
  - pose proof (client_static_range x Hs). unfold shad, SHB, SEGTOP_A in *. lia.
Qed.
Lemma cpx_client : forall live x, (forall e, In e live0 -> In e live) -> CPX x -> aclient live [(Fr, 1%nat)] spa x.
Proof.
  intros live x HL [[Ha _]|(Hs & _)]; [| right; left; exact Hs].
  apply (aclient_mono live0 [] usp live [(Fr, 1%nat)] spa x Ha HL); [intros e []| lia].
Qed.

Lemma stat_of_cpx : forall m, agree_on CPX m0 m -> forall a : word, in_ranges IO_FP (bv_unsigned a) -> m a = m0 a.
Proof. intros m AG a Ha. apply AG. right. exact (IO_stat _ Ha). Qed.
Lemma lib_of_cpx : forall m, agree_on CPX m0 m -> LIB_A m.
Proof. intros m AG. apply (LIB_A_statC m0 m G_LIB). eapply agree_sub; [exact AG|]. intros x Hx. right. exact Hx. Qed.
Lemma err_of_cpx : forall m, agree_on CPX m0 m -> ERR_rep m.
Proof. intros m AG. exact (ERR_loc m0 m G_ERR (stat_of_cpx m AG)). Qed.
Lemma out_of_cpx : forall m so, agree_on CPX m0 m -> OUT_rep so m0 -> OUT_rep so m.
Proof. intros m so AG HO. exact (OUT_loc so m0 m HO (stat_of_cpx m AG)). Qed.
Lemma ssp_of_cpx : forall (Σ : rts RT) m, ART RT Σ m -> agree_on CPX m0 m -> io_ssp m.
Proof.
  intros Σ m HA AG. destruct G_SSP as (g & _ & G). exists g. split; [exact (proj2 (af_got_lib RT AF Σ m HA))|].
  apply (ro_cells_agree asegs m0 m _ _ G). eapply agree_sub; [exact AG|]. intros x Hx. cbn [cells_size csize Nat.add] in Hx.
  right. split; [apply client_static_intro; lia| unfold ZHC_DATA_A, ZHC_DATALEN_A; lia].
Qed.
Lemma pay_of_cpx : forall m, agree_on CPX m0 m -> bytes_at asegs m D bs.
Proof.
  intros m AG. apply (bytes_at_agree asegs m0 m _ _ G_BS). eapply agree_sub; [exact AG|]. intros x Hx. rewrite G_bs in Hx.
  destruct G_pay as (p & k & Hin & H1 & H2). destruct (G_live0 p k Hin) as ((A0 & A1 & A2 & _) & _). left. split.
  - right; right; left. exists p, k. split; [exact Hin| lia].
  - apply outside_of_not_in_ranges'. intros (lo' & hi' & HR & Hx').  apply in_app_or in HR. destruct HR as [HR|HR].
    + pose proof (client_static_range x (proj1 (LIB_img x (ex_intro _ lo' (ex_intro _ hi' (conj HR Hx')))))). unfold SEGTOP_A in *. lia.
    + pose proof (client_static_range x (proj1 (IO_img x (ex_intro _ lo' (ex_intro _ hi' (conj HR Hx')))))). unfold SEGTOP_A in *. lia.
Qed.

Lemma chunk_apart : forall (Σ : rts RT) m p k, ART RT Σ m -> rt_frames RT Σ = [(Fr, 1%nat)] -> rt_sp0 RT Σ = sp00 ->
  In (p, k) (rt_live RT Σ) -> apart p k.
Proof.
  intros Σ m p k HA FRS SP0 Hin.
  destruct (af_live_range RT AF Σ m p k HA Hin) as (R0 & R1 & R2). rewrite SP0 in R1.
  assert (INF : In (Fr, 1%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  pose proof (proj2 (proj2 (proj2 (af_frames_range RT AF Σ m Fr 1 HA INF))) p k Hin) as FRA. change (fs_size 1) with 128 in FRA.
  pose proof (proj1 (af_fshadow_apart RT AF Σ m Fr 1 HA INF) p k Hin) as FSA. change (fs_size 1) with 128 in FSA.
  rewrite (shad_add Fr 128) in FSA by (clear - G_F64; Z.div_mod_to_equations; lia). change (128 / 8) with 16 in FSA.
  split; [exact R0|]. split; [lia|]. split; [exact R2|]. split; [exact FRA| exact FSA].
Qed.

Lemma COK : forall (Σ : rts RT) (m : mem), stk asegs m lo spa -> rt_sp0 RT Σ = sp00 -> call_ok RT Σ m (wz spa) lo.
Proof.
  intros Σ m A1 A2. unfold call_ok. rewrite unsigned_lit by ul. rewrite A2. split; [exact A1|]. split; [exact G_low|]. split; [ul|]. split; [ul|].
  clear - G_spa32. Z.div_mod_to_equations. lia.
Qed.

Lemma UNW : forall (m : mem) r, 0 <= r < 2^47 -> In [r; e_fuzz_ret] SITE_TRACES -> rw_cells asegs m (usp + -16) [C8 c0; C8 cra] ->
  unwind_ch m (wz r) (wz usp) (wz spa).
Proof.
  intros m r Rr Hr REC. exists [e_fuzz_ret]. rewrite !unsigned_lit by ul.
  split; [exact Hr|]. cbn [uw_chain]. split; [ul|]. split; [clear - G_usp16; Z.div_mod_to_equations; lia|]. split; [ul|].
  exists (bv_unsigned c0). split; [pose proof (bv_unsigned_in_range 64 c0) as R; change (bv_modulus 64) with (2^64) in R; lia|].
  rewrite Z_to_bv_bv_unsigned, <- G_ra. split; [exact REC| exact G_c0].
Qed.

Lemma rw_CB8_word : forall (m : mem) a (j : list byte), rw_cells asegs m a [CB 8 j] -> exists z, 0 <= z < 2^64 /\ rw_cells asegs m a [C8 (wz z)].
Proof.
  intros m a j H. pose proof H as [[[L _] _] _]. cbn [cell_wf] in L.
  destruct (le8_of_bytes j L) as (z & Hz & E). exists z. split; [exact Hz|].
  apply (rw_cells_recast m a _ _ H); [exact (conj I I)|]. cbn [cells_bytes cbytes app]. rewrite E, app_nil_r. reflexivity.
Qed.
Lemma rw_CB1_C1 : forall (m : mem) a (l : list byte), rw_cells asegs m a [CB 1 l] -> exists x, rw_cells asegs m a [C1 x].
Proof.
  intros m a l H. pose proof H as [[[L _] _] _]. cbn [cell_wf] in L. destruct l as [|x [|y l]]; cbn in L; try lia.
  exists x. apply (rw_cells_recast m a _ _ H); [exact (conj I I)| reflexivity].
Qed.

Definition FZPS (m : mem) (v24 v32 v40 v48 v56 : word) : Prop :=
  (exists cs, rw_cells asegs m spa cs /\ Z.of_nat (cells_size cs) = 24)
  /\ rw_cells asegs m (spa + 24) [C8 v24; C8 v32; C8 v40; C8 v48; C8 v56]
  /\ (exists cs, rw_cells asegs m (spa + 64) cs /\ Z.of_nat (cells_size cs) = 16)
  /\ rw_cells asegs m (spa + 80) [C8 (wz Fr)]
  /\ (exists cs, rw_cells asegs m (spa + 88) cs /\ Z.of_nat (cells_size cs) = usp + -104 - (spa + 88))
  /\ rw_cells asegs m (usp + -104) (fz_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra).
Definition FZP (m : mem) (v24 v32 v40 v48 v56 : word) (sd sn : Z) : Prop :=
  FZPS m v24 v32 v40 v48 v56 /\ (exists h0 h1 h2, rw_cells asegs m Fr [C8 h0; C8 h1; C8 h2]) /\ zhc_statics m sd sn.
Definition FZPF (x : Z) : Prop :=
  spa <= x < usp \/ Fr <= x < Fr + 24 \/ ZHC_DATA_A <= x < ZHC_DATA_A + 8 \/ ZHC_DATALEN_A <= x < ZHC_DATALEN_A + 8.

Local Ltac tr1 H AG := apply (rw_cells_agree_nw asegs _ _ _ _ H); eapply agree_sub; [exact AG|]; intros x Hx; cbn [cells_size csize Nat.add] in Hx.
Local Ltac tr2 H AGF := apply (rw_cells_agree_nw asegs _ _ _ _ H); apply AGF; intros x Hx; cbn [cells_size csize Nat.add] in Hx.

Lemma FZPS_agree : forall m m' v24 v32 v40 v48 v56, FZPS m v24 v32 v40 v48 v56 -> agree_on (fun x => spa <= x < usp) m m' -> FZPS m' v24 v32 v40 v48 v56.
Proof.
  intros m m' v24 v32 v40 v48 v56 ((cs0 & S0 & Z0) & SL & (cs1 & S1 & Z1) & S80 & (cs2 & S2 & Z2) & SAV) AG.
  unfold fz_saved in *.
  split; [exists cs0; split; [tr1 S0 AG; ul| exact Z0]|].
  split; [tr1 SL AG; ul|].
  split; [exists cs1; split; [tr1 S1 AG; ul| exact Z1]|].
  split; [tr1 S80 AG; ul|].
  split; [exists cs2; split; [tr1 S2 AG; ul| exact Z2]|].
  tr1 SAV AG; ul.
Qed.
Lemma FZP_agree : forall m m' v24 v32 v40 v48 v56 sd sn, FZP m v24 v32 v40 v48 v56 sd sn -> agree_on FZPF m m' -> FZP m' v24 v32 v40 v48 v56 sd sn.
Proof.
  intros m m' v24 v32 v40 v48 v56 sd sn (PS & (h0 & h1 & h2 & HDR) & (DA & DL)) AG. unfold FZPF in AG.
  split; [apply (FZPS_agree m m' _ _ _ _ _ PS); eapply agree_sub; [exact AG|]; intros x Hx; left; exact Hx|].
  split; [exists h0, h1, h2; tr1 HDR AG; right; left; lia|].
  split; [tr1 DA AG; unfold ZHC_DATA_A in *; lia| tr1 DL AG; unfold ZHC_DATALEN_A in *; lia].
Qed.
Lemma FZPF_client : forall live x, FZPF x -> aclient live [(Fr, 1%nat)] spa x.
Proof.
  intros live x [H|[H|[H|H]]].
  - left. ul.
  - right; right; right; left. exists Fr, 1%nat. split; [left; reflexivity| change (fs_size 1) with 128; lia].
  - right; left. apply client_static_intro. unfold ZHC_DATA_A in H. lia.
  - right; left. apply client_static_intro. unfold ZHC_DATALEN_A in H. lia.
Qed.
Lemma FZPF_not_chunk : forall q k x, apart q k -> FZPF x -> ~ (q <= x < q + k).
Proof. intros q k x (A0 & A1 & A2 & A3 & A4) [H|[H|[H|H]]]; [ul| lia| unfold ZHC_DATA_A, SEGTOP_A in *; lia| unfold ZHC_DATALEN_A, SEGTOP_A in *; lia]. Qed.
Lemma FZPF_not_locals : forall x, FZPF x -> ~ (Fr + 24 <= x < Fr + 128).
Proof. intros x [H|[H|[H|H]]]; [ul| lia| unfold ZHC_DATA_A, SEGTOP_A in *; lia| unfold ZHC_DATALEN_A, SEGTOP_A in *; lia]. Qed.
Lemma FZPF_not_shadow : forall x, FZPF x -> ~ (shad Fr <= x < shad Fr + 16).
Proof. intros x [H|[H|[H|H]]]; [pose proof SHLO; ul| pose proof SEPH; lia| unfold ZHC_DATA_A, shad, SHB, SEGTOP_A in *; lia| unfold ZHC_DATALEN_A, shad, SHB, SEGTOP_A in *; lia]. Qed.

Lemma FZPS_stk : forall m v24 v32 v40 v48 v56, FZPS m v24 v32 v40 v48 v56 -> stk asegs m lo spa -> stk asegs m lo usp.
Proof.
  intros m v24 v32 v40 v48 v56 ((cs0 & S0 & Z0) & SL & (cs1 & S1 & Z1) & S80 & (cs2 & S2 & Z2) & SAV) ST.
  pose proof (stk_release asegs m lo spa cs0 ST S0 ltac:(ul)) as ST1. rewrite Z0 in ST1.
  pose proof (stk_release asegs m lo _ _ ST1 SL ltac:(ul)) as ST2. cbn [cells_size csize Nat.add] in ST2. replace (spa + 24 + Z.of_nat 40) with (spa + 64) in ST2 by lia.
  pose proof (stk_release asegs m lo _ _ ST2 S1 ltac:(ul)) as ST3. rewrite Z1 in ST3. replace (spa + 64 + 16) with (spa + 80) in ST3 by lia.
  pose proof (stk_release asegs m lo _ _ ST3 S80 ltac:(ul)) as ST4. cbn [cells_size csize Nat.add] in ST4. replace (spa + 80 + Z.of_nat 8) with (spa + 88) in ST4 by lia.
  pose proof (stk_release asegs m lo _ _ ST4 S2 ltac:(ul)) as ST5. rewrite Z2 in ST5. replace (spa + 88 + (usp + -104 - (spa + 88))) with (usp + -104) in ST5 by lia.
  pose proof (stk_release asegs m lo _ _ ST5 SAV ltac:(ul)) as ST6. unfold fz_saved in ST6. cbn [cells_size csize Nat.add] in ST6.
  replace (usp + -104 + Z.of_nat 104) with usp in ST6 by lia. exact ST6.
Qed.

Definition FZS (pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR x1 (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v (wz (shad Fr)) (wz Fr) s11v t3 t4 t5 t6)
     F pc fc None m (seg_rom asegs).

Definition SURV (x : Z) : Prop := lo <= x < usp \/ CPX x.
Lemma surv_not_frame : forall x, SURV x -> ~ (Fr <= x < Fr + 128) /\ ~ (shad Fr <= x < shad Fr + 16).
Proof. intros x [H|H]; [pose proof SHLO; split; lia| exact (cpx_not_frame x H)]. Qed.
Lemma surv_not_flag : forall lk x fl, SURV x -> ~ aclient (lk ++ live0) [(Fr, 1%nat)] USTACK_TOP fl -> fl + 1 <= sp00 - STACK_WIN -> x <> fl.
Proof.
  intros lk x fl [H|[[H _]|(H & _)]] NC FL E; subst x.
  - ul.
  - destruct H as [H|[H|[(p & k & Hin & H)|[(f & k & [] & _)|(f & k & [] & _)]]]].
    + ul.
    + apply NC. right; left. exact H.
    + apply NC. right; right; left. exists p, k. split; [apply in_or_app; right; exact Hin| exact H].
  - apply NC. right; left. exact H.
Qed.

Definition EPIQ (lk : list (Z * Z)) (cred : Z) : config -> Prop :=
  fun c => exists (Σ' : rts RT),
    ASTA RT Σ' PMc (fun ms => exists m', ret_st cra (wz usp) gp (wz TP_A) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) m' ms
       /\ rt_after_f RT Σ' usp lo m0 m' /\ agree_on CPX m0 m') c
    /\ rt_live RT Σ' = lk ++ live0 /\ rt_frames RT Σ' = [] /\ rt_sp0 RT Σ' = sp00 /\ cred <= rt_credit RT Σ'.

Lemma fz_epi_cps : forall (Σ : rts RT) (m : mem) (lk : list (Z * Z)) v24 v32 v40 v48 v56 sd sn
    (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 : word) F fc,
  ART RT Σ m -> mem_inv asegs m -> stk asegs m lo spa ->
  rt_live RT Σ = lk ++ live0 -> rt_frames RT Σ = [(Fr, 1%nat)] -> rt_sp0 RT Σ = sp00 ->
  FZP m v24 v32 v40 v48 v56 sd sn -> rw_cells asegs m (shad Fr) fz_sh0 -> agree_on CPX m0 m ->
  cps asegs (ASTA RT Σ PMc (eq (FZS (wz 0x85080) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz Fr) s3v s4v s5v s6v s7v s8v s11v t3 t4 t5 t6 F fc m)))
    (EPIQ lk (rt_credit RT Σ)).
Proof using AF G_F64 G_Fhi G_Flo G_Fseg G_live0 G_low G_room G_sp0w G_spa G_top bs.
  intros Σ1 m1 lk v24 v32 v40 v48 v56 sd sn x1 t0' t1' t2' a0 a1' a2' a3' a4' a5' a6' a7' s3v s4v s5v s6v s7v s8v s11v t3' t4' t5' t6' F' fc'
    ART1 MI1 ST1 LV1 FRS1 SP1 FP SH1 CP1 T c Hc1 Hk.
  pose proof FP as ((_ & _ & _ & _ & _ & SAV) & (h0 & h1 & h2 & HDR) & _).
  assert (HDR0 : rw_cells asegs m1 Fr [C8 h0]) by (apply (rw_cells_app m1 Fr [C8 h0] [C8 h1; C8 h2]) in HDR; exact (proj1 HDR)).
  pose proof (fz_wE1a usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU h0 x1
                t0' t1' t2' a0 a1' a2' a3' a4' a5' a6' a7' s3v s4v s5v s6v s7v s8v s11v t3' t4' t5' t6' F' fc' m1 SH1 HDR0 MI1) as W.
  unfold FZS in Hc1. to_cps RT AF W c Hc1 Σ1 (PMfd_mat_stable F0 fs0). intros cf2 Hc2.
  destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & -> & MU2 & WM2 & MI2 & SH2 & HDR2) & Hc2'). clear Hc2.
  assert (AG2 : agree_on SURV m1 m2).
  { apply (agree_of_munch _ _ _ _ MU2). intros x Hx. destruct (surv_not_frame x Hx) as (N1 & N2). cbn [outside]. split; [exact N2| split; [lia| exact I]]. }
  assert (ART2 : ART RT Σ1 m2).
  { apply (af_frame RT AF Σ1 m1 m2 spa ART1); [rewrite SP1; ul| | exact WM2]. intros a Ha. apply MU2. cbn [outside].
    split; [| split; [| exact I]]; intros Hin; apply Ha; rewrite FRS1.
    - right; right; right; right. exists Fr, 1%nat. split; [left; reflexivity|]. change (fs_size 1) with 128.
      rewrite (shad_add Fr 128) by (clear - G_F64; Z.div_mod_to_equations; lia). exact Hin.
    - right; right; right; left. exists Fr, 1%nat. split; [left; reflexivity| change (fs_size 1) with 128; lia]. }
  destruct (af_frame_release RT AF Σ1 m2 Fr 1%nat [] ART2 FRS1) as (Σ2 & fl & FLC & FLN & FL0 & FLB & FLP & REL).
  change (fs_size 1) with 128 in FLP. replace (Fr + 128 - 8) with (Fr + 120) in FLP by lia. rewrite LV1, FRS1 in FLN. rewrite SP1 in FLB.
  pose proof (fz_wE1b usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU fl (Z_to_bv 8 1) x1
                t0' t1' t2' (wz (-11)) a1' a2' a3' a4' a5' a6' a7' s3v s4v s5v s6v s7v s8v s11v t3' t4' t5' t6' F' fc' m2 ltac:(ul) FLP FLC MI2) as W3.
  to_cps RT AF W3 cf2 Hc2' Σ1 (PMfd_mat_stable F0 fs0). intros cf3 Hc3.
  destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (m3 & -> & MU3 & WM3 & MI3 & FLC3) & Hc3'). clear Hc3.
  destruct (REL m3 MU3 WM3 FLC3) as (ART4 & FRS4 & LV4 & SP4 & CR4 & AL4 & ARTM4).
  assert (AG3 : agree_on SURV m2 m3).
  { apply (agree_of_munch _ _ _ _ MU3). intros x Hx. pose proof (surv_not_flag lk x fl Hx FLN FLB). cbn [outside]. split; [lia| exact I]. }
  assert (AGS : agree_on SURV m1 m3) by (exact (agree_trans _ m1 m2 m3 AG2 AG3)).
  assert (SAV3 : rw_cells asegs m3 (usp + -104) (fz_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)).
  { apply (rw_cells_agree_nw asegs m1 m3 _ _ SAV). eapply agree_sub; [exact AGS|]. intros x Hx. unfold fz_saved in Hx.
    cbn [cells_size csize Nat.add] in Hx. left. ul. }
  pose proof (fz_wE2 usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU x1
                t0' t1' t2' (wz fl) a1' a2' a3' a4' a5' a6' a7' (wz Fr) s3v s4v s5v s6v s7v s8v s11v t3' t4' t5' t6'
                c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra F' fc' m3 SAV3 MI3) as W4.
  to_cps RT AF W4 cf3 Hc3' Σ1 (PMfd_mat_stable F0 fs0). intros cf4 Hc4. apply Hk.
  exists Σ2. split; [| split; [rewrite LV4; exact LV1| split; [exact FRS4| split; [rewrite SP4; exact SP1| rewrite CR4; lia]]]].
  eapply ASTA_conseq; [exact (ASTA_switch RT Σ1 Σ2 _ _ cf4 Hc4 AL4 ARTM4)|]. intros ms RS. exists m3. split; [exact RS|].
  assert (PS3 : FZPS m3 v24 v32 v40 v48 v56).
  { apply (FZPS_agree m1 m3 _ _ _ _ _ (proj1 FP)). eapply agree_sub; [exact AGS|]. intros x Hx. left. ul. }
  assert (ST3 : stk asegs m3 lo spa) by (apply (stk_agree_nw asegs m1 m3 _ _ ST1); eapply agree_sub; [exact AGS|]; intros x Hx; left; ul).
  split; [split; [exact ART4| split; [exact MI3| exact (FZPS_stk m3 _ _ _ _ _ PS3 ST3)]]|].
  apply (agree_trans _ m0 m1 m3 CP1). eapply agree_sub; [exact AGS|]. intros x Hx. right. exact Hx.
Qed.

Lemma acc_byte : forall (m : mem) a k i, acc asegs m a k -> 0 <= i < k -> exists b, ro_cells asegs m (shad (a + i)) [C1 b] /\ sh_ok b (a + i).
Proof. intros m a k i H Hi. destruct (H i Hi) as (b & HB & OK). exists b. split; [exact (conj (conj I I) HB)| exact OK]. Qed.

Lemma loc_client : forall live x, Fr <= x < Fr + 120 -> aclient live [(Fr, 1%nat)] spa x.
Proof. intros live x H. right; right; right; left. exists Fr, 1%nat. split; [left; reflexivity| change (fs_size 1) with 128; lia]. Qed.
Lemma sh_client : forall live x, shad Fr <= x < shad Fr + 16 -> aclient live [(Fr, 1%nat)] spa x.
Proof.
  intros live x H. right; right; right; right. exists Fr, 1%nat. split; [left; reflexivity|]. change (fs_size 1) with 128.
  rewrite (shad_add Fr 128) by (clear - G_F64; Z.div_mod_to_equations; lia). change (128 / 8) with 16. exact H.
Qed.
Lemma chunk_client : forall live q k x, In (q, k) live -> q <= x < q + k -> aclient live [(Fr, 1%nat)] spa x.
Proof. intros live q k x Hin H. right; right; left. exists q, k. split; [exact Hin| exact H]. Qed.

Lemma cpx_not_chunk : forall (Σ : rts RT) m q k l1 l2 x, ART RT Σ m -> rt_live RT Σ = l1 ++ (q, k) :: l2 -> (forall e, In e live0 -> In e l2) ->
  apart q k -> CPX x -> ~ (q <= x < q + k).
Proof.
  intros Σ m q k l1 l2 x HA LV HL (A0 & A1 & A2 & A3 & A4) [[Ha _]|(Hs & _)].
  - destruct Ha as [H|[H|[(p & k' & Hin & H)|[(f & k' & [] & _)|(f & k' & [] & _)]]]]; [ul| pose proof (client_static_range x H); ul|].
    pose proof (af_live_disj RT AF Σ m q k p k' l1 l2 HA LV ltac:(apply in_or_app; right; apply HL; exact Hin)) as DJ.
    destruct (G_live0 p k' Hin) as (_ & KP). lia.
  - pose proof (client_static_range x Hs). ul.
Qed.

Lemma zlen_of : forall (Σ : rts RT) m (g v : Z) (pre post : list cell), rt_frames RT Σ = [(Fr, 1%nat)] ->
  rw_cells asegs m (shad Fr) (pre ++ C1 (Z_to_bv 8 0) :: post) -> Z.of_nat (cells_size pre) = g -> (g = 4 \/ g = 8 \/ g = 12) ->
  rw_cells asegs m (Fr + 8 * g) [C8 (wz v)] -> zlen_cell RT Σ m (Fr + 8 * g) v.
Proof.
  intros Σ m g v pre post FRS SH Hg G3 CELL.
  split; [exact CELL|]. split; [clear - G_F64 G3; Z.div_mod_to_equations; lia|]. split.
  - apply (rw_cells_app m (shad Fr) pre (C1 (Z_to_bv 8 0) :: post)) in SH as [_ SH]. rewrite Hg in SH.
    apply (rw_cells_app m (shad Fr + g) [C1 (Z_to_bv 8 0)] post) in SH as [SH _]. apply rw_cells_bytes in SH. cbn [cells_bytes cbytes app] in SH.
    change 8 with (8 * Z.of_nat 1) at 2. apply acc_of_zero_bytes; [clear - G_F64 G3; Z.div_mod_to_equations; lia| pose proof W_F0; lia|].
    rewrite (shad_add Fr (8 * g)) by (clear - G_F64 G3; Z.div_mod_to_equations; lia). replace (8 * g / 8) with g by lia. exact SH.
  - exists Fr, 1%nat. split; [rewrite FRS; left; reflexivity|]. change (fs_size 1) with 128. lia.
Qed.

Definition FRONTQ (c : config) : Prop :=
  (* fixed asan build (oss-fuzz #16582): TWO cases. (M) compress2 returned Z_MEM_ERROR by the binary's word test: the
     state at fz_wL's start (the free path), nothing of uncompress done, with fz_back_cps's precondition (Fr+96 holds n3).
     (U) the uncompress return state, as before, with the rule 5 registers and the new frame vector. *)
  (exists (Σ : rts RT) (m : mem) (p1 p2 : Z) (out : list Z) (tout rc : Z) (j32 : list byte),
    ASTA RT Σ PMc (fun ms => exists (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s7v s8v : word) F fc,
        ms = FZS (wz 0x84f80) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
               (wz Fr) (wz p1) (wz ZHC_DATALEN_HI) (wz cl) (wz ZHC_DATA_HI) s7v s8v (wz SHB) t3 t4 t5 t6 F fc m) c
    /\ ART RT Σ m /\ mem_inv asegs m /\ stk asegs m lo spa
    /\ rt_live RT Σ = [(p2, n3); (p1, cl)] ++ live0 /\ rt_frames RT Σ = [(Fr, 1%nat)] /\ rt_sp0 RT Σ = sp00
    /\ C0 - 1 - mcost cl - mcost n3 - ZHC_C2_COST - ZHC_U2_COST <= rt_credit RT Σ
    /\ FZP m (wz cmz) (wz (Fr + 96)) (wz p2) (wz b2) (wz b0) (D + 3) n3 /\ rw_cells asegs m (shad Fr) fz_sh1 /\ agree_on CPX m0 m
    /\ rw_cells asegs m (Fr + 32) [CB 8 j32] /\ rw_cells asegs m (Fr + 64) [C8 (wz tout)] /\ rw_cells asegs m (Fr + 96) [C8 (wz n3)]
    /\ apart p1 cl /\ apart p2 n3 /\ (p1 + cl <= p2 \/ p2 + n3 <= p1) /\ p1 mod 16 = 0 /\ p2 mod 16 = 0
    /\ bytes_at asegs m p1 (to_bytes (zstore (zrepeat 0 cl) 0 out)) /\ c2_pure za cl datz (b0 mod 10) = Some (out, tout, rc)
    /\ Forall (fun c => 0 <= c < 256) out /\ zlength out = tout /\ 0 <= tout <= cl)
  \/
  (exists (Σ : rts RT) (m : mem) (p1 p2 : Z) (out uout : list Z) (tout rc ulen rc2 : Z) (j32 : list byte),
    ASTA RT Σ PMc (fun ms => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc,
        ms = FZS (ret_pc (wz 0x84f5c)) (wz 0x84f5c) t0 t1 t2 (wint rc2) a1 a2 a3 a4 a5 a6 a7
               (wz Fr) (wz p1) (wz ZHC_DATALEN_HI) (wz cl) (wz ZHC_DATA_HI) (wz (-4)) (wz (Fr + 64)) (wz SHB) t3 t4 t5 t6 F fc m) c
    /\ ART RT Σ m /\ mem_inv asegs m /\ stk asegs m lo spa
    /\ rt_live RT Σ = [(p2, n3); (p1, cl)] ++ live0 /\ rt_frames RT Σ = [(Fr, 1%nat)] /\ rt_sp0 RT Σ = sp00
    /\ C0 - 1 - mcost cl - mcost n3 - ZHC_C2_COST - ZHC_U2_COST <= rt_credit RT Σ
    /\ FZP m (wz cmz) (wz (Fr + 96)) (wz p2) (wz b2) (wz b0) (D + 3) n3 /\ rw_cells asegs m (shad Fr) fz_sh1 /\ agree_on CPX m0 m
    /\ rw_cells asegs m (Fr + 32) [CB 8 j32] /\ rw_cells asegs m (Fr + 64) [C8 (wz tout)] /\ rw_cells asegs m (Fr + 96) [C8 (wz ulen)]
    /\ apart p1 cl /\ apart p2 n3 /\ (p1 + cl <= p2 \/ p2 + n3 <= p1) /\ p1 mod 16 = 0 /\ p2 mod 16 = 0
    /\ bytes_at asegs m p1 (to_bytes (zstore (zrepeat 0 cl) 0 out)) /\ bytes_at asegs m p2 (to_bytes (zstore (zrepeat 0 n3) 0 uout))
    /\ c2_pure za cl datz (b0 mod 10) = Some (out, tout, rc) /\ u2_pure za n3 out = Some (uout, ulen, rc2)
    /\ Forall (fun c => 0 <= c < 256) out /\ zlength out = tout /\ 0 <= tout <= cl
    /\ zlength uout <= n3 /\ 0 <= ulen < 2^64).

Lemma fz_front_cps : forall (Σ : rts RT) (m : mem) (v24 v32 v40 v48 v56 : word) (sd sn : Z) (j32 j64 j96 : list byte)
    (t0 t1 t2 a6 a7 s5v s6v s7v s11v t3 t4 t5 t6 : word) F fc,
  ART RT Σ m -> mem_inv asegs m -> stk asegs m lo spa ->
  rt_live RT Σ = live0 -> rt_frames RT Σ = [(Fr, 1%nat)] -> rt_sp0 RT Σ = sp00 -> C0 - 1 <= rt_credit RT Σ ->
  Z.of_nat (length live0) + FUZZ_LIVE <= LIVE_MAX ->
  FZP m v24 v32 v40 v48 v56 sd sn -> rw_cells asegs m (shad Fr) fz_sh0 -> agree_on CPX m0 m ->
  rw_cells asegs m (Fr + 32) [CB 8 j32] -> rw_cells asegs m (Fr + 64) [CB 8 j64] -> rw_cells asegs m (Fr + 96) [CB 8 j96] ->
  cps asegs (ASTA RT Σ PMc (eq (FZS (wz 0x84e30) (wz 0x84d6c) t0 t1 t2 (wz (n + - (ZC_MAX + 1))) (wz (9 - ZC_MAX)) (wz 0x84cf8) (wz (-14)) (wz (-8)) (wz (-15)) a6 a7
                                    (wz Fr) (wz n) (wz D) s5v s6v s7v s11v (wz SHB) t3 t4 t5 t6 F fc m)))
    FRONTQ.
Proof using ALLG.
  intros Σ m v24 v32 v40 v48 v56 sd sn j32 j64 j96 t0 t1 t2 a6 a7 s5v s6v s7v s11v t3 t4 t5 t6 F fc
    ART0 MI0 ST0 LV0 FRS0 SP0 CR0 LMAX FP0 SH0 CP0 F32 F64 F96 T c Hc Hk.
  pose proof G_NR as NR. pose proof CLR as CR. pose proof CLTOP as (CT1 & CT2 & CT3). pose proof W_D as (D0 & DLO & D47). pose proof b_range as (B0 & B1 & B2).
  pose proof G_n as GN. unfold ZC_MIN in GN.
  destruct G_pay as (pp & pk & PIN & PLO & PHI).
  pose proof (MST := PMfd_mat_stable F0 fs0).

  pose proof (pay_of_cpx m CP0) as BD. destruct bs_bytes3 as (r & EBS & ER).
  assert (BD0 : bytes_at asegs m D [Z_to_bv 8 b0] /\ bytes_at asegs m (D + 1) [Z_to_bv 8 b1] /\ bytes_at asegs m (D + 2) [Z_to_bv 8 b2]).
  { rewrite EBS in BD. change (Z_to_bv 8 b0 :: Z_to_bv 8 b1 :: Z_to_bv 8 b2 :: r) with ([Z_to_bv 8 b0] ++ [Z_to_bv 8 b1] ++ [Z_to_bv 8 b2] ++ r) in BD.
    apply bytes_at_app in BD as [X0 BD]. apply bytes_at_app in BD as [X1 BD]. apply bytes_at_app in BD as [X2 _]. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ] in X1, X2.
    replace (D + 1 + 1) with (D + 2) in X2 by lia. exact (conj X0 (conj X1 X2)). }
  destruct BD0 as (BY0 & BY1 & BY2).
  pose proof (proj2 (af_acc_live RT AF Σ m pp pk ART0 ltac:(rewrite LV0; exact PIN))) as ACCP.
  destruct (acc_byte m pp pk (D - pp) ACCP ltac:(lia)) as (sb0 & SB0 & OK0). replace (pp + (D - pp)) with D in SB0, OK0 by lia.
  destruct (acc_byte m pp pk (D + 1 - pp) ACCP ltac:(lia)) as (sb1 & SB1 & OK1). replace (pp + (D + 1 - pp)) with (D + 1) in SB1, OK1 by lia.
  destruct (acc_byte m pp pk (D + 2 - pp) ACCP ltac:(lia)) as (sb2 & SB2 & OK2). replace (pp + (D + 2 - pp)) with (D + 2) in SB2, OK2 by lia.

  pose proof (fz_wC1 usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU D sb0 t0 t1 t2
                (wz (n + - (ZC_MAX + 1))) (wz (9 - ZC_MAX)) (wz 0x84cf8) (wz (-14)) (wz (-8)) (wz (-15)) a6 a7 (wz Fr) (wz n) s5v s6v s7v s11v t3 t4 t5 t6 F fc m
                ltac:(lia) SB0 OK0 MI0) as W.
  unfold FZS in Hc. to_cps RT AF W c Hc Σ MST. intros cf1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (q0 & q1 & ->) & Hc1'). clear Hc1.

  pose proof (fz_wC2 usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU D b0 sb1 t0 t1 t2 q0 q1 (wz 0x84cf8) (wz (-14)) (wz (-8)) (wz (-15)) a6 a7
                (wz Fr) (wz n) s5v s6v s7v s11v t3 t4 t5 t6 F fc m D0 ltac:(lia) B0 BY0 SB1 OK1 MI0) as W.
  to_cps RT AF W cf1 Hc1' Σ MST. intros cf2 Hc2.
  destruct (ASTA_unpack RT Σ _ _ cf2 Hc2) as (ms2 & (q2 & q3 & ->) & Hcf2). clear Hc2.

  pose proof (fz_wC3a usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU D b0 b1 t0 t1 t2 q2 q3 (wz (-8)) (wz (-15)) a6 a7
                (wz Fr) (wz n) s5v s6v s7v s11v t3 t4 t5 t6 F fc m D0 ltac:(lia) B1 BY1 MI0) as W.
  to_cps RT AF W cf2 Hcf2 Σ MST. intros cf3 Hc3.
  destruct (ASTA_unpack RT Σ _ _ cf3 Hc3) as (ms3 & (q4 & q5 & q6 & ->) & Hcf3). clear Hc3. fold cmz in Hcf3.

  destruct FP0 as (((cs0 & S0 & Z0) & SL & (cs1 & S1 & Z1) & S80 & (cs2 & S2 & Z2) & SAV) & (h0 & h1 & h2 & HDR) & (DA & DL)).
  pose proof (proj1 (rw_cells_app m (spa + 24) [C8 v24; C8 v32; C8 v40; C8 v48] [C8 v56]) SL) as [SL4 SL56]. cbn [cells_size csize Nat.add] in SL56.
  replace (spa + 24 + Z.of_nat 32) with (spa + 56) in SL56 by lia.
  pose proof (fz_wC3b usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU D b0 sb2 (cells_bytes [C8 v56]) t0 t1 t2 q4 q5 q6 (wz (-8)) (wz (-15)) a6 a7
                (wz Fr) (wz n) s5v s6v s7v (wz cmz) t3 t4 t5 t6 F fc m D0 ltac:(lia) B0 SB2 OK2 (rw_C8_CB m _ _ SL56) MI0) as W.
  to_cps RT AF W cf3 Hcf3 Σ MST. intros cf4 Hc4.
  destruct (ASTA_unpack RT Σ _ _ cf4 Hc4) as (ms4 & (m4 & q7 & q8 & -> & MU4 & WM4 & MI4 & SL56') & Hcf4). clear Hc4.

  assert (AG4 : agree_on (fun x => ~ (spa + 56 <= x < spa + 64)) m m4) by (apply (agree_of_munch _ _ _ _ MU4); intros x Hx; cbn [outside]; split; [exact Hx| exact I]).
  assert (BY2' : bytes_at asegs m4 (D + 2) [Z_to_bv 8 b2]) by (apply (bytes_at_agree asegs m m4 _ _ BY2); eapply agree_sub; [exact AG4|]; intros x Hx; cbn in Hx; ul).
  pose proof (proj1 (rw_cells_app m (spa + 24) [C8 v24; C8 v32; C8 v40] [C8 v48]) SL4) as [SL3 SL48]. cbn [cells_size csize Nat.add] in SL48.
  replace (spa + 24 + Z.of_nat 24) with (spa + 48) in SL48 by lia.
  assert (SL48' : rw_cells asegs m4 (spa + 48) [C8 v48]) by (tr1 SL48 AG4; lia).

  pose proof (fz_wC4 usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU D n b0 b2 (cells_bytes [C8 v48]) t0 t1 t2 (wz (D + 2)) q7 q8 (wz (-8)) (wz (-15)) a6 a7
                (wz Fr) s5v s6v s7v (wz cmz) t3 t4 t5 t6 F fc m4 D0 ltac:(lia) ltac:(ul) B2 BY2' (rw_C8_CB m4 _ _ SL48') ltac:(ul) MI4) as W.
  to_cps RT AF W cf4 Hcf4 Σ MST. intros cf5 Hc5.
  destruct (ASTA_unpack RT Σ _ _ cf5 Hc5) as (ms5 & (m5 & -> & MU5 & WM5 & MI5 & SL48'') & Hcf5). clear Hc5.
  assert (AG5 : agree_on (fun x => ~ (spa + 48 <= x < spa + 56)) m4 m5) by (apply (agree_of_munch _ _ _ _ MU5); intros x Hx; cbn [outside]; split; [exact Hx| exact I]).

  unfold e_compressBound in Hcf5.
  pose proof (CBD (wz 0x84eb0) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz (n + -3)) q7 q8 (wz b0) (wz (-8)) (wz (-15)) a6 a7
                (wz Fr) (wz n) (wz (D + 3)) s5v s6v (wz (n + -3)) (wz cmz) (wz (shad Fr)) (wz Fr) (wz SHB) t3 t4 t5 t6 F fc m5 (n + -3) ltac:(ul) eq_refl MI5) as W.
  unfold e_compressBound in W. to_cps RT AF W cf5 Hcf5 Σ MST. intros cf6 Hc6.
  destruct (ASTA_unpack RT Σ _ _ cf6 Hc6) as (ms6 & (u0 & u1 & u2 & w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & u3 & u4 & u5 & u6 & -> & HB) & Hcf6). clear Hc6.
  specialize (HB ltac:(unfold ZH_MAX; ul)). rewrite <- zc_bound_z_bound in HB. fold n3 in HB. fold cl in HB. subst w0.

  assert (AG45 : agree_on (fun x => ~ (spa + 48 <= x < spa + 64)) m m5).
  { apply (agree_trans _ m m4 m5); [eapply agree_sub; [exact AG4|]| eapply agree_sub; [exact AG5|]]; intros x Hx; cbv beta in *; lia. }
  assert (DA5 : rw_cells asegs m5 ZHC_DATA_A [C8 (wz sd)]) by (tr1 DA AG45; unfold ZHC_DATA_A in *; ul).
  assert (DL5 : rw_cells asegs m5 ZHC_DATALEN_A [C8 (wz sn)]) by (tr1 DL AG45; unfold ZHC_DATALEN_A in *; ul).
  pose proof (fz_wD usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU D n cl (wz sd) (wz sn) u0 u1 u2 w1 w2 w3 w4 w5 w6 w7 s5v s6v (wz cmz) u3 u4 u5 u6 F fc m5
                ltac:(ul) D0 D47 ltac:(ul) DA5 DL5 MI5) as W.
  to_cps RT AF W cf6 Hcf6 Σ MST. intros cf7 Hc7.
  destruct (ASTA_unpack RT Σ _ _ cf7 Hc7) as (ms7 & (m7 & -> & MU7 & WM7 & MI7 & STAT7) & Hcf7). clear Hc7. fold n3 in STAT7, Hcf7.
  assert (AG7 : agree_on (fun x => ~ (ZHC_DATA_A <= x < ZHC_DATA_A + 8) /\ ~ (ZHC_DATALEN_A <= x < ZHC_DATALEN_A + 8)) m5 m7)
    by (apply (agree_of_munch _ _ _ _ MU7); intros x [Hx1 Hx2]; cbn [outside]; exact (conj Hx1 (conj Hx2 I))).

  assert (AGP : agree_on (fun x => ~ (spa + 48 <= x < spa + 64) /\ ~ (ZHC_DATA_A <= x < ZHC_DATA_A + 8) /\ ~ (ZHC_DATALEN_A <= x < ZHC_DATALEN_A + 8)) m m7).
  { apply (agree_trans _ m m5 m7); [eapply agree_sub; [exact AG45|]; intros x Hx; cbv beta in *; lia|].
    eapply agree_sub; [exact AG7|]. intros x Hx. cbv beta in *. exact (proj2 Hx). }
  assert (CP7 : agree_on CPX m0 m7).
  { apply (agree_trans _ m0 m m7 CP0). eapply agree_sub; [exact AGP|]. intros x Hx. pose proof (cpx_not_stack x Hx). pose proof (cpx_not_statics x Hx). ul. }
  assert (ART7 : ART RT Σ m7).
  { apply (af_frame RT AF Σ m m7 spa ART0); [rewrite SP0; ul| | exact (wmono_trans _ _ _ _ (wmono_trans _ _ _ _ WM4 WM5) WM7)].
    intros a Ha. apply AGP. rewrite LV0, FRS0 in Ha. split; [| split]; intros Hin; apply Ha.
    - left. ul.
    - right; left. apply client_static_intro. unfold ZHC_DATA_A in Hin. lia.
    - right; left. apply client_static_intro. unfold ZHC_DATALEN_A in Hin. lia. }
  assert (ST7 : stk asegs m7 lo spa) by (apply (stk_agree_nw asegs m m7 _ _ ST0); eapply agree_sub; [exact AGP|]; intros x Hx; ul).
  assert (SLOTS7 : rw_cells asegs m7 (spa + 24) [C8 v24; C8 v32; C8 v40; C8 (wz b2); C8 (wz b0)]).
  { apply (proj2 (rw_cells_app m7 (spa + 24) [C8 v24; C8 v32; C8 v40] [C8 (wz b2); C8 (wz b0)])). cbn [cells_size csize Nat.add].
    replace (spa + 24 + Z.of_nat 24) with (spa + 48) by lia. split; [tr1 SL3 AGP; ul|].
    apply (proj2 (rw_cells_app m7 (spa + 48) [C8 (wz b2)] [C8 (wz b0)])). cbn [cells_size csize Nat.add]. replace (spa + 48 + Z.of_nat 8) with (spa + 56) by lia.
    split; [tr1 SL48'' AG7; ul|].
    assert (AG57 : agree_on (fun x => ~ (spa + 48 <= x < spa + 56) /\ ~ (ZHC_DATA_A <= x < ZHC_DATA_A + 8) /\ ~ (ZHC_DATALEN_A <= x < ZHC_DATALEN_A + 8)) m4 m7).
    { apply (agree_trans _ m4 m5 m7); [eapply agree_sub; [exact AG5|]| eapply agree_sub; [exact AG7|]]; intros x Hx; cbv beta in *; lia. }
    tr1 SL56' AG57; ul. }
  assert (FP7 : FZP m7 v24 v32 v40 (wz b2) (wz b0) (D + 3) n3).
  { split; [| split; [exists h0, h1, h2; tr1 HDR AGP; pose proof SEPH; pose proof W_SEPS; unfold ZHC_DATA_A, ZHC_DATALEN_A, SEGTOP_A in *; lia| exact STAT7]].
    split; [exists cs0; split; [tr1 S0 AGP; unfold ZHC_DATA_A, ZHC_DATALEN_A; ul| exact Z0]|]. split; [exact SLOTS7|].
    split; [exists cs1; split; [tr1 S1 AGP; unfold ZHC_DATA_A, ZHC_DATALEN_A; ul| exact Z1]|]. split; [tr1 S80 AGP; unfold ZHC_DATA_A, ZHC_DATALEN_A; ul|].
    split; [exists cs2; split; [tr1 S2 AGP; unfold ZHC_DATA_A, ZHC_DATALEN_A; ul| exact Z2]|]. unfold fz_saved in *. tr1 SAV AGP; unfold ZHC_DATA_A, ZHC_DATALEN_A; ul. }
  assert (SH7 : rw_cells asegs m7 (shad Fr) fz_sh0) by (unfold fz_sh0 in *; tr1 SH0 AGP; pose proof SHLO; pose proof SEPH; unfold shad, SHB in *; ul).
  assert (F32_7 : rw_cells asegs m7 (Fr + 32) [CB 8 j32]) by (tr1 F32 AGP; unfold ZHC_DATA_A, ZHC_DATALEN_A, SEGTOP_A in *; ul).
  assert (F64_7 : rw_cells asegs m7 (Fr + 64) [CB 8 j64]) by (tr1 F64 AGP; unfold ZHC_DATA_A, ZHC_DATALEN_A, SEGTOP_A in *; ul).
  assert (F96_7 : rw_cells asegs m7 (Fr + 96) [CB 8 j96]) by (tr1 F96 AGP; unfold ZHC_DATA_A, ZHC_DATALEN_A, SEGTOP_A in *; ul).
  clear AG4 AG5 AG45 AG7 AGP MU4 MU5 MU7 WM4 WM5 WM7 MI4 MI5 SL56' SL48' SL48'' SLOTS7 STAT7 BY2' DA5 DL5 SL3 SL4 SL56 SL48 S0 S1 S2 S80 SAV HDR SL DA DL SH0 F32 F64 F96 Hcf6 Hcf5 Hcf4 Hcf3 Hcf2 Hc1'.
  clear cs0 cs1 cs2 Z0 Z1 Z2 h0 h1 h2 BD BY0 BY1 BY2 SB0 SB1 SB2 OK0 OK1 OK2 sb0 sb1 sb2 ACCP.
  assert (ESPA : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; ul).
  assert (CRN : 2147483647 <= rt_credit RT Σ) by (unfold FUZZ_COST in G_C0; cbn in G_C0; clear - CR0 G_C0; lia).
  assert (LIVEMAX : Z.of_nat (length live0) + 16 <= 64) by (unfold FUZZ_LIVE, LIVE_MAX in LMAX; exact LMAX).

  assert (SAV16 : forall mm vv24 vv32 vv40 vv48 vv56 sdd snn, FZP mm vv24 vv32 vv40 vv48 vv56 sdd snn -> rw_cells asegs mm (usp + -16) [C8 c0; C8 cra]).
  { intros mm vv24 vv32 vv40 vv48 vv56 sdd snn ((_ & _ & _ & _ & _ & SAVm) & _). unfold fz_saved in SAVm.
    apply (rw_cells_app mm (usp + -104) [C8 c11; C8 c10; C8 c9; C8 c8; C8 c7; C8 c6; C8 c5; C8 c4; C8 c3; C8 c2; C8 c1] [C8 c0; C8 cra]) in SAVm as [_ X].
    cbn [cells_size csize Nat.add] in X. replace (usp + -104 + Z.of_nat 88) with (usp + -16) in X by lia. exact X. }
  apply (zcn_calloc RT NEEDS Σ PMc (wz 0x84ed0) (wz spa) gp (wz TP_A) u0 u1 u2 (wz usp) (wz spa) (wz 1) (wz cl) w2 w3 w4 w5 w6 w7
           (wz Fr) (wz n) (wz ZHC_DATALEN_HI) (wz cl) (wz ZHC_DATA_HI) (wz n3) (wz cmz) (wz (shad Fr)) (wz Fr) (wz SHB) u3 u4 u5 u6 F fc m7 cl lo
           (PMfd_fdfs_only _ _) MST); try reflexivity; try assumption.
  { lia. }
  { rewrite LV0. unfold LIVE_MAX. lia. }
  { unfold mcost. destruct (cl <=? 64512); ul. }
  { exact (COK Σ m7 ST7 SP0). }
  { apply (UNW m7 0x84ed0 ltac:(lia)); [unfold SITE_TRACES, e_fuzz_ret; apply in_or_app; right; cbn; tauto| exact (SAV16 _ _ _ _ _ _ _ _ FP7)]. }
  intros cf8 (Σ1 & p1 & Hc8 & LV1 & FRS1 & SP1 & CR1 & P10 & P1A & P1T).
  destruct (ASTA_unpack RT Σ1 _ _ cf8 Hc8) as (ms8 & (m8 & RS8 & (ART8 & MI8 & WM8 & ST8) & PRES8 & WR8 & ACC8 & BZ8) & Hc8'). clear Hc8.
  destruct RS8 as (x0 & x1 & x2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & x3 & x4 & x5 & x6 & F8 & fc8 & ->).
  rewrite ESPA in ST8, PRES8. rewrite LV0, FRS0 in PRES8. rewrite LV0 in LV1. rewrite FRS0 in FRS1. rewrite SP0 in SP1.
  assert (AG8 : forall P : Z -> Prop, (forall x, P x -> aclient live0 [(Fr, 1%nat)] spa x) -> agree_on P m7 m8) by (intros P HP; exact (agree_of_pres _ _ _ _ _ _ PRES8 HP)).
  assert (FP8 : FZP m8 v24 v32 v40 (wz b2) (wz b0) (D + 3) n3) by (apply (FZP_agree m7 m8 _ _ _ _ _ _ _ FP7); apply AG8; intros x Hx; exact (FZPF_client _ x Hx)).
  assert (SH8 : rw_cells asegs m8 (shad Fr) fz_sh0) by (unfold fz_sh0 in *; tr1 SH7 (AG8 _ (sh_client live0)); lia).
  assert (F32_8 : rw_cells asegs m8 (Fr + 32) [CB 8 j32]) by (tr1 F32_7 (AG8 _ (loc_client live0)); lia).
  assert (F64_8 : rw_cells asegs m8 (Fr + 64) [CB 8 j64]) by (tr1 F64_7 (AG8 _ (loc_client live0)); lia).
  assert (F96_8 : rw_cells asegs m8 (Fr + 96) [CB 8 j96]) by (tr1 F96_7 (AG8 _ (loc_client live0)); lia).
  assert (CP8 : agree_on CPX m0 m8) by (apply (agree_trans _ m0 m7 m8 CP7); apply AG8; intros x Hx; exact (cpx_client live0 x ltac:(intros e He; exact He) Hx)).
  assert (AP1 : apart p1 cl) by (apply (chunk_apart Σ1 m8 p1 cl ART8 FRS1 SP1); rewrite LV1; left; reflexivity).
  clear Hcf7 PRES8 AG8 WM8 ART7 MI7 ST7 FP7 SH7 F32_7 F64_7 F96_7 CP7 m7.

  pose proof (fz_wE usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU n p1 x0 x1 x2 y1 y2 y3 y4 y5 y6 y7
                (wz Fr) (wz n) (wz cl) (wz cmz) x3 x4 x5 x6 F8 fc8 m8 ltac:(ul) ltac:(ul) MI8) as W.
  fold n3 in W. to_cps RT AF W cf8 Hc8' Σ1 MST. intros cf9 Hc9.
  destruct (ASTA_unpack RT Σ1 _ _ cf9 Hc9) as (ms9 & (m9 & -> & MU9 & WM9 & MI9) & Hc9'). clear Hc9 Hc8'.
  (* fixed asan build: fz_wE stores nothing (the level stays in s8 until fz_wF), so m9 agrees with m8 everywhere *)
  assert (AG9 : agree_on (fun _ => True) m8 m9) by (apply (agree_of_munch _ _ _ _ MU9); intros x _; cbn [outside]; exact I).
  assert (ART9 : ART RT Σ1 m9).
  { apply (af_frame RT AF Σ1 m8 m9 spa ART8); [rewrite SP1; ul| | exact WM9]. intros a _. apply AG9. exact I. }
  assert (ST9 : stk asegs m9 lo spa) by (apply (stk_agree_nw asegs m8 m9 _ _ ST8); eapply agree_sub; [exact AG9|]; intros x _; exact I).
  assert (FP9 : FZP m9 v24 v32 v40 (wz b2) (wz b0) (D + 3) n3) by (apply (FZP_agree m8 m9 _ _ _ _ _ _ _ FP8); intros x _; apply AG9; exact I).
  assert (SH9 : rw_cells asegs m9 (shad Fr) fz_sh0) by (apply (rw_cells_agree_nw asegs _ _ _ _ SH8); eapply agree_sub; [exact AG9|]; intros x _; exact I).
  assert (F32_9 : rw_cells asegs m9 (Fr + 32) [CB 8 j32]) by (apply (rw_cells_agree_nw asegs _ _ _ _ F32_8); eapply agree_sub; [exact AG9|]; intros x _; exact I).
  assert (F64_9 : rw_cells asegs m9 (Fr + 64) [CB 8 j64]) by (apply (rw_cells_agree_nw asegs _ _ _ _ F64_8); eapply agree_sub; [exact AG9|]; intros x _; exact I).
  assert (F96_9 : rw_cells asegs m9 (Fr + 96) [CB 8 j96]) by (apply (rw_cells_agree_nw asegs _ _ _ _ F96_8); eapply agree_sub; [exact AG9|]; intros x _; exact I).
  assert (CP9 : agree_on CPX m0 m9) by (apply (agree_trans _ m0 m8 m9 CP8); eapply agree_sub; [exact AG9|]; intros x _; exact I).
  assert (BZ9 : bytes_at asegs m9 p1 (repeat (Z_to_bv 8 0) (Z.to_nat cl))) by (apply (bytes_at_agree asegs m8 m9 _ _ BZ8); eapply agree_sub; [exact AG9|]; intros x _; exact I).
  clear FP8 AG9 MU9 WM9 MI8 ART8 ST8 SH8 F32_8 F64_8 F96_8 CP8 BZ8 WR8 ACC8 m8.

  apply (zcn_calloc RT NEEDS Σ1 PMc (wz 0x84ee4) (wz spa) gp (wz TP_A) x0 x1 x2 (wz usp) (wz spa) (wz 1) (wz n3) y2 y3 y4 y5 y6 y7
           (wz Fr) (wz p1) (wz ZHC_DATALEN_HI) (wz cl) (wz ZHC_DATA_HI) (wz n3) (wz cmz) (wz (shad Fr)) (wz Fr) (wz SHB) x3 x4 x5 x6 F8 fc8 m9 n3 lo
           (PMfd_fdfs_only _ _) MST); try reflexivity; try assumption.
  { pose proof (zc_bound_eqn ZC_MAX ltac:(unfold ZC_MAX; lia)). ul. }
  { rewrite LV1. cbn [length]. unfold LIVE_MAX. lia. }
  { rewrite CR1. unfold mcost. destruct (cl <=? 64512); destruct (n3 <=? 64512); ul. }
  { exact (COK Σ1 m9 ST9 SP1). }
  { apply (UNW m9 0x84ee4 ltac:(lia)); [unfold SITE_TRACES, e_fuzz_ret; apply in_or_app; right; cbn; tauto| exact (SAV16 _ _ _ _ _ _ _ _ FP9)]. }
  intros cf10 (Σ2 & p2 & Hc10 & LV2 & FRS2 & SP2 & CR2 & P20 & P2A & P2T).
  destruct (ASTA_unpack RT Σ2 _ _ cf10 Hc10) as (ms10 & (m10 & RS10 & (ART10 & MI10 & WM10 & ST10) & PRES10 & WR10 & ACC10 & BZ10) & Hc10'). clear Hc10.
  destruct RS10 as (x0' & x1' & x2' & y1' & y2' & y3' & y4' & y5' & y6' & y7' & x3' & x4' & x5' & x6' & F10 & fc10 & ->).
  rewrite ESPA in ST10, PRES10. rewrite LV1, FRS1 in PRES10. rewrite LV1 in LV2. rewrite FRS1 in FRS2. rewrite SP1 in SP2.
  assert (AG10 : forall P : Z -> Prop, (forall x, P x -> aclient ((p1, cl) :: live0) [(Fr, 1%nat)] spa x) -> agree_on P m9 m10) by (intros P HP; exact (agree_of_pres _ _ _ _ _ _ PRES10 HP)).
  assert (FP10 : FZP m10 v24 v32 v40 (wz b2) (wz b0) (D + 3) n3) by (apply (FZP_agree m9 m10 _ _ _ _ _ _ _ FP9); apply AG10; intros x Hx; exact (FZPF_client _ x Hx)).
  assert (SH10 : rw_cells asegs m10 (shad Fr) fz_sh0) by (unfold fz_sh0 in *; tr1 SH9 (AG10 _ (sh_client _)); lia).
  assert (F32_10 : rw_cells asegs m10 (Fr + 32) [CB 8 j32]) by (tr1 F32_9 (AG10 _ (loc_client _)); lia).
  assert (F64_10 : rw_cells asegs m10 (Fr + 64) [CB 8 j64]) by (tr1 F64_9 (AG10 _ (loc_client _)); lia).
  assert (F96_10 : rw_cells asegs m10 (Fr + 96) [CB 8 j96]) by (tr1 F96_9 (AG10 _ (loc_client _)); lia).
  assert (CP10 : agree_on CPX m0 m10) by (apply (agree_trans _ m0 m9 m10 CP9); apply AG10; intros x Hx; exact (cpx_client _ x ltac:(intros e He; apply in_cons; exact He) Hx)).
  assert (BZ10' : bytes_at asegs m10 p1 (repeat (Z_to_bv 8 0) (Z.to_nat cl))).
  { apply (bytes_at_agree asegs m9 m10 _ _ BZ9). apply AG10. intros x Hx. rewrite repeat_length in Hx. apply (chunk_client _ p1 cl); [left; reflexivity| lia]. }
  assert (AP2 : apart p2 n3) by (apply (chunk_apart Σ2 m10 p2 n3 ART10 FRS2 SP2); rewrite LV2; left; reflexivity).
  assert (DJ12 : p1 + cl <= p2 \/ p2 + n3 <= p1).
  { pose proof (af_live_disj RT AF Σ2 m10 p2 n3 p1 cl [] ((p1, cl) :: live0) ART10 ltac:(rewrite LV2; reflexivity) ltac:(left; reflexivity)). lia. }
  clear Hc9' PRES10 AG10 WM10 ART9 MI9 ST9 FP9 SH9 F32_9 F64_9 F96_9 CP9 BZ9 m9.

  destruct FP10 as ((S0 & SL & S1 & S80 & S2 & SAV) & HDR & STAT10).
  (* fixed asan build: fz_wF stores the level, the destLen cell address Fr+96 and the second buffer at spa+24 / 32 / 40 *)
  pose proof (proj1 (rw_cells_app m10 (spa + 24) [C8 v24; C8 v32; C8 v40] [C8 (wz b2); C8 (wz b0)]) SL) as [SL3 SL45]. cbn [cells_size csize Nat.add] in SL45.
  replace (spa + 24 + Z.of_nat 24) with (spa + 48) in SL45 by lia.
  pose proof (proj1 (rw_cells_app m10 (spa + 48) [C8 (wz b2)] [C8 (wz b0)]) SL45) as [SL48 SL56]. cbn [cells_size csize Nat.add] in SL56.
  replace (spa + 48 + Z.of_nat 8) with (spa + 56) in SL56 by lia.
  assert (SL3' : rw_cells asegs m10 (spa + 24) [CB 8 (cells_bytes [C8 v24]); CB 8 (cells_bytes [C8 v32]); CB 8 (cells_bytes [C8 v40])]).
  { apply (rw_cells_recast m10 _ _ _ SL3); [| cbn [cells_bytes cbytes app]; rewrite !app_nil_r; reflexivity].
    cbn [cells_wf cell_wf cells_bytes cbytes app]. rewrite !app_nil_r. split; [apply length_le8| split; [apply length_le8| split; [apply length_le8| exact I]]]. }
  assert (P1R : 0 < p1 < 2^64) by ul. assert (P2R : 0 < p2 < 2^64) by ul. assert (CL32 : 0 <= cl < 2^32) by ul. assert (N26 : 0 <= n < 2^26) by ul.
  pose proof (fz_wF usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU D n cl p1 p2 b0 (wz cmz)
                (cells_bytes [C8 v24]) (cells_bytes [C8 v32]) (cells_bytes [C8 v40]) j64 j96
                x0' x1' x2' y1' y2' y3' y4' y5' y6' y7' x3' x4' x5' x6' F10 fc10 m10
                P1R P2R B0 CL32 D0 D47 N26 SL3' (proj1 SL56) SH10 F64_10 F96_10 STAT10 MI10) as W.
  fold n3 in W. to_cps RT AF W cf10 Hc10' Σ2 MST. intros cf11 Hc11.
  destruct (ASTA_unpack RT Σ2 _ _ cf11 Hc11) as (ms11 & (m11 & -> & MU11 & WM11 & MI11 & SL2'' & SH11 & F64_11 & F96_11 & STAT11) & Hc11'). clear Hc11 Hc10'.
  assert (AG11 : agree_on (fun x => ~ (spa + 24 <= x < spa + 48) /\ ~ (shad Fr <= x < shad Fr + 16) /\ ~ (Fr + 64 <= x < Fr + 72) /\ ~ (Fr + 96 <= x < Fr + 104)) m10 m11).
  { apply (agree_of_munch _ _ _ _ MU11). intros x (X1 & X2 & X3 & X4). cbn [outside]. split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [exact X4| exact I]. }
  assert (ART11 : ART RT Σ2 m11).
  { apply (af_frame RT AF Σ2 m10 m11 spa ART10); [rewrite SP2; ul| | exact WM11]. intros a Ha. apply AG11. rewrite FRS2 in Ha.
    split; [intros Hin; apply Ha; left; ul|]. split; [intros Hin; apply Ha; exact (sh_client _ _ Hin)|].
    split; intros Hin; apply Ha; apply loc_client; lia. }
  assert (ST11 : stk asegs m11 lo spa) by (apply (stk_agree_nw asegs m10 m11 _ _ ST10); eapply agree_sub; [exact AG11|]; intros x Hx; pose proof SHLO; ul).
  assert (FP11 : FZP m11 (wz cmz) (wz (Fr + 96)) (wz p2) (wz b2) (wz b0) (D + 3) n3).
  { split; [| split; [destruct HDR as (h0 & h1 & h2 & HDR); exists h0, h1, h2; tr1 HDR AG11; pose proof SEPH; ul| exact STAT11]].
    destruct S0 as (cs0 & S0 & Z0). destruct S1 as (cs1 & S1 & Z1). destruct S2 as (cs2 & S2 & Z2). pose proof SHLO as SHL.
    split; [exists cs0; split; [tr1 S0 AG11; ul| exact Z0]|].
    split. { apply (proj2 (rw_cells_app m11 (spa + 24) [C8 (wz cmz); C8 (wz (Fr + 96)); C8 (wz p2)] [C8 (wz b2); C8 (wz b0)])). cbn [cells_size csize Nat.add].
             replace (spa + 24 + Z.of_nat 24) with (spa + 48) by lia. split; [exact SL2''| tr1 SL45 AG11; ul]. }
    split; [exists cs1; split; [tr1 S1 AG11; ul| exact Z1]|]. split; [tr1 S80 AG11; ul|].
    split; [exists cs2; split; [tr1 S2 AG11; ul| exact Z2]|]. unfold fz_saved in *. tr1 SAV AG11; ul. }
  assert (F32_11 : rw_cells asegs m11 (Fr + 32) [CB 8 j32]) by (tr1 F32_10 AG11; pose proof SEPH; ul).
  assert (CP11 : agree_on CPX m0 m11).
  { apply (agree_trans _ m0 m10 m11 CP10). eapply agree_sub; [exact AG11|]. intros x Hx. pose proof (cpx_not_stack x Hx). pose proof (cpx_not_frame x Hx). ul. }
  assert (BZ11 : bytes_at asegs m11 p1 (to_bytes (zrepeat 0 cl))).
  { rewrite to_bytes_zerosC. apply (bytes_at_agree asegs m10 m11 _ _ BZ10'). eapply agree_sub; [exact AG11|]. intros x Hx. rewrite repeat_length in Hx.
    destruct AP1 as (_ & A1 & _ & A3 & A4). ul. }
  assert (BZ11b : bytes_at asegs m11 p2 (to_bytes (zrepeat 0 n3))).
  { rewrite to_bytes_zerosC. apply (bytes_at_agree asegs m10 m11 _ _ BZ10). eapply agree_sub; [exact AG11|]. intros x Hx. rewrite repeat_length in Hx.
    destruct AP2 as (_ & A1 & _ & A3 & A4). ul. }
  clear S0 SL S1 S80 S2 SAV HDR STAT10 SL3 SL45 SL48 SL56 SL3' SL2'' AG11 MU11 WM11 MI10 ART10 ST10 SH10 F32_10 F64_10 F96_10 CP10 BZ10 BZ10' WR10 ACC10 m10.

  pose proof sel_eqs as (ELV & ECM & EFL).
  destruct (c2_pure za cl datz (b0 mod 10)) as [[[out tout] rc]|] eqn:EC2.
  2:{ exfalso. apply (zo_c2C za the_zapiC_ok cl datz (b0 mod 10)); [pose proof (zo_boundC za the_zapiC_ok n3 ltac:(ul)); unfold ZBC_MAX; fold cl in *; ul| rewrite datz_len; unfold ZBC_MAX; ul| exact datz_bytes| pose proof (Z.mod_pos_bound b0 10 ltac:(lia)); lia| exact EC2]. }
  unfold e_compress2 in Hc11'.
  apply (C2 Σ2 PMc (wz 0x84f40) (wz spa) gp (wz TP_A) x0' x1' x2' (wz usp) (wz spa) (wz p1) (wz (Fr + 64)) (wz (D + 3)) (wz n3) (wz (b0 mod 10)) y5' y6' y7'
           (wz Fr) (wz p1) (wz ZHC_DATALEN_HI) (wz cl) (wz ZHC_DATA_HI) (wz n3) (wz (Fr + 64)) (wz (shad Fr)) (wz Fr) (wz SHB) x3' x4' x5' x6' F10 fc10 m11
           p1 cl (Fr + 64) (D + 3) n3 (b0 mod 10) datz (zrepeat 0 cl) out tout rc lo (PMfd_fdfs_only _ _) MST
           eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl EC2 BZ11); try assumption.
  { unfold zlength, zrepeat. rewrite repeat_length. lia. }
  { rewrite LV2. apply in_cons. left. reflexivity. }
  { exact (zlen_of Σ2 m11 8 cl [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14))]
             _ FRS2 SH11 eq_refl ltac:(lia) F64_11). }
  { rewrite to_bytes_datz. pose proof (pay_of_cpx m11 CP11) as BD. rewrite EBS in BD.
    change (Z_to_bv 8 b0 :: Z_to_bv 8 b1 :: Z_to_bv 8 b2 :: r) with ([Z_to_bv 8 b0; Z_to_bv 8 b1; Z_to_bv 8 b2] ++ r) in BD.
    apply bytes_at_app in BD as [_ BD]. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ] in BD. rewrite <- ER. exact BD. }
  { exact datz_bytes. }
  { exact datz_len. }
  { lia. }
  { exists pp, pk. split; [rewrite LV2; apply in_cons, in_cons; exact PIN| fold n3; unfold n3; lia]. }
  { pose proof (af_live_disj RT AF Σ2 m11 p1 cl pp pk [(p2, n3)] live0 ART11 ltac:(rewrite LV2; reflexivity) ltac:(apply in_cons; exact PIN)). unfold n3. lia. }
  { reflexivity. }
  { pose proof (Z.mod_pos_bound b0 10 ltac:(lia)). lia. }
  { split; [exact ART11|]. split; [exact MI11|]. rewrite ESPA. split; [exact ST11|]. rewrite SP2. split; [exact G_low|]. split; [ul|]. split; [ul|].
    split; [clear - G_spa32; Z.div_mod_to_equations; lia|]. split; [ul|]. rewrite FRS2. cbn. lia. }
  { exact (lib_of_cpx m11 CP11). }
  { rewrite LV2. cbn [length]. unfold LIVE_MAX. lia. }
  { rewrite CR2, CR1. unfold mcost, ZHC_C2_COST, ZCA_BLK_COST, ZA_DEFL_COSTC, ZA_END_COST. destruct (cl <=? 64512); destruct (n3 <=? 64512); ul. }
  intros cf12 (Σ3 & Hc12 & LV3 & FRS3 & SP3 & CR3).
  destruct (ASTA_unpack RT Σ3 _ _ cf12 Hc12) as (ms12 & (m12 & RS12 & (ART12 & MI12 & ST12) & PRES12 & Packed) & Hc12'). clear Hc12.
  apply Codec.compress_size in Packed.
  destruct Packed as (BO12 & OLEN & TOUT & OFB & F64_12 & LIB12).
  change (bytes_at asegs m12 p1 (to_bytes (zstore (zrepeat 0 cl) 0 out))) in BO12.
  symmetry in OLEN. change (zlength out = tout) in OLEN.
  destruct RS12 as (g0 & g1 & g2 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & g3 & g4 & g5 & g6 & F12 & fc12 & ->).
  rewrite ESPA in ST12, PRES12. rewrite LV2, FRS2 in PRES12. rewrite LV2 in LV3. rewrite FRS2 in FRS3. rewrite SP2 in SP3.
  assert (AG12 : forall P : Z -> Prop, (forall x, P x -> aclient ((p2, n3) :: (p1, cl) :: live0) [(Fr, 1%nat)] spa x /\ ~ (p1 <= x < p1 + cl) /\ ~ (Fr + 64 <= x < Fr + 72)) -> agree_on P m11 m12).
  { intros P HP. apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES12). intros x Hx. destruct (HP x Hx) as (X1 & X2 & X3). split; [exact X1|]. cbn [outside]. split; [exact X2|]. split; [clear - X3; lia| exact I]. }
  assert (L2SUB : forall e, In e live0 -> In e ((p2, n3) :: (p1, cl) :: live0)) by (intros e He; apply in_cons, in_cons; exact He).
  assert (FP12 : FZP m12 (wz cmz) (wz (Fr + 96)) (wz p2) (wz b2) (wz b0) (D + 3) n3).
  { apply (FZP_agree m11 m12 _ _ _ _ _ _ _ FP11). apply AG12. intros x Hx. split; [exact (FZPF_client _ x Hx)|]. split; [exact (FZPF_not_chunk p1 cl x AP1 Hx)| pose proof (FZPF_not_locals x Hx); lia]. }
  assert (SH12 : rw_cells asegs m12 (shad Fr) fz_sh1) by (unfold fz_sh1 in *; tr2 SH11 AG12; split; [exact (sh_client _ _ Hx)|]; destruct AP1 as (_ & _ & _ & A3 & A4); pose proof SEPH; lia).
  assert (F32_12 : rw_cells asegs m12 (Fr + 32) [CB 8 j32]) by (tr2 F32_11 AG12; split; [apply loc_client; lia|]; destruct AP1 as (_ & _ & _ & A3 & A4); lia).
  assert (F96_12 : rw_cells asegs m12 (Fr + 96) [C8 (wz n3)]) by (tr2 F96_11 AG12; split; [apply loc_client; lia|]; destruct AP1 as (_ & _ & _ & A3 & A4); lia).
  assert (CP12 : agree_on CPX m0 m12).
  { apply (agree_trans _ m0 m11 m12 CP11). apply AG12. intros x Hx. split; [exact (cpx_client _ x L2SUB Hx)|].
    split; [exact (cpx_not_chunk Σ2 m11 p1 cl [(p2, n3)] live0 x ART11 LV2 ltac:(intros e He; exact He) AP1 Hx)| pose proof (cpx_not_frame x Hx); lia]. }
  assert (BZ12b : bytes_at asegs m12 p2 (to_bytes (zrepeat 0 n3))).
  { apply (bytes_at_agree asegs m11 m12 _ _ BZ11b). apply AG12. intros x Hx. rewrite to_bytes_lengthC in Hx. unfold zrepeat in Hx. rewrite repeat_length in Hx.
    split; [apply (chunk_client _ p2 n3); [left; reflexivity| lia]|]. destruct AP2 as (_ & _ & _ & A3 & A4). lia. }
  try clear Hc11'. try clear PRES12. try clear AG12. try clear LIB12. clear ART11 MI11 ST11 FP11 SH11 F32_11 F64_11 F96_11 CP11 BZ11 BZ11b. try clear m11.

  (* fixed asan build (oss-fuzz #16582): the harness tests compress2's return code against Z_MEM_ERROR (s7 = -4) before
     uncompress. fz_wGw (fwalk2 e4) splits on that word test; it reads spa+32 / spa+40 and Fr+64 and writes nothing. *)
  pose proof FP12 as ((_ & SLG & _) & _ & _).
  pose proof (proj1 (rw_cells_app m12 (spa + 24) [C8 (wz cmz)] [C8 (wz (Fr + 96)); C8 (wz p2); C8 (wz b2); C8 (wz b0)]) SLG) as [_ SLG2].
  cbn [cells_size csize Nat.add] in SLG2. replace (spa + 24 + Z.of_nat 8) with (spa + 32) in SLG2 by lia.
  pose proof (proj1 (rw_cells_app m12 (spa + 32) [C8 (wz (Fr + 96)); C8 (wz p2)] [C8 (wz b2); C8 (wz b0)]) SLG2) as [SL32 _].
  pose proof (fz_wGw usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU n cl p1 p2 rc tout g0 g1 g2 k1 k2 k3 k4 k5 k6 k7 g3 g4 g5 g6 F12 fc12 m12
                ltac:(ul) (proj1 F64_12) (proj1 SL32) MI12) as W.
  fold n3 in W. to_cps RT AF W cf12 Hc12' Σ3 MST. intros cf13 Hc13.
  destruct (ASTA_unpack RT Σ3 _ _ cf13 Hc13) as (ms13 & [(WEQ & ->)|(WNE & ->)] & Hc13'); clear Hc13 Hc12'.
  { (* M: compress2 returned Z_MEM_ERROR (word test): the binary goes straight to the free path at fz_wL's start; nothing
       of uncompress runs. The uncompress cost is not spent, so the credit bound of the U case holds a fortiori. *)
    apply Hk. left. exists Σ3, m12, p1, p2, out, tout, rc, j32.
    split. { apply (ASTA_conseq RT Σ3 _ _ _ cf13 Hc13'). intros ms <-. unfold FZS. do 20 eexists. reflexivity. }
    split; [exact ART12|]. split; [exact MI12|]. split; [exact ST12|]. split; [exact LV3|]. split; [exact FRS3|]. split; [exact SP3|].
    split. { assert (U2P : 0 <= ZHC_U2_COST)
               by first [ (apply Z.leb_le; vm_compute; reflexivity) | (unfold ZHC_U2_COST, ZCA_BLK_COST, ZA_INFL_COSTC, ZA_END_COST; lia) ].
             rewrite CR2, CR1 in CR3. clear - CR0 CR3 U2P. lia. }
    split; [exact FP12|]. split; [exact SH12|]. split; [exact CP12|].
    split; [exact F32_12|]. split; [exact F64_12|]. split; [exact F96_12|].
    split; [exact AP1|]. split; [exact AP2|]. split; [exact DJ12|]. split; [exact P1A|]. split; [exact P2A|].
    split; [exact BO12|]. split; [exact EC2|].
    split; [exact OFB|]. split; [exact OLEN| exact TOUT]. }
  (* U: compress2's return code is not Z_MEM_ERROR (word test): the uncompress call, as before, with the rule 5 registers;
     fz_wGw wrote nothing, so the m12 facts stand. *)

  destruct (u2_pure za n3 out) as [[[uout ulen] rc2]|] eqn:EU2.
  2:{ exfalso. apply (zo_u2C za the_zapiC_ok n3 out); [pose proof (zo_boundC za the_zapiC_ok n3 ltac:(ul)); unfold ZBC_MAX; ul| rewrite OLEN; unfold ZBC_MAX; ul| exact OFB| exact EU2]. }
  unfold e_uncompress in Hc13'.
  assert (TOUTB : 0 <= tout <= zc_bound za (ZC_MAX - 3)) by lia.
  apply (UNC Σ3 PMc (wz 0x84f5c) (wz spa) gp (wz TP_A) g0 g1 g2 (wz usp) (wz spa) (wz p2) (wz (Fr + 96)) (wz p1) (wz tout) k4 k5 k6 k7
           (wz Fr) (wz p1) (wz ZHC_DATALEN_HI) (wz cl) (wz ZHC_DATA_HI) (wz (-4)) (wz (Fr + 64)) (wz (shad Fr)) (wz Fr) (wz SHB) g3 g4 g5 g6 F12 fc12 m12
           p2 n3 (Fr + 96) p1 tout out (zrepeat 0 n3) uout ulen rc2 lo (PMfd_fdfs_only _ _) MST
           eq_refl eq_refl eq_refl eq_refl eq_refl); try assumption.
  { unfold zlength, zrepeat. rewrite repeat_length. lia. }
  { rewrite LV3. left. reflexivity. }
  { exact (zlen_of Σ3 m12 12 n3 [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14));
                                  C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14))] _ FRS3 SH12 eq_refl ltac:(lia) F96_12). }
  { pose proof BO12 as X. rewrite (zstore_zrepeat0C out cl) in X by lia. rewrite to_bytes_appC in X. apply bytes_at_app in X as [X _]. exact X. }
  { exists p1, cl. split; [rewrite LV3; apply in_cons; left; reflexivity| lia]. }
  { lia. }
  { pose proof CLR. lia. }
  { split; [exact ART12|]. split; [exact MI12|]. rewrite ESPA. split; [exact ST12|]. rewrite SP3. split; [exact G_low|]. split; [ul|]. split; [ul|].
    split; [clear - G_spa32; Z.div_mod_to_equations; lia|]. split; [ul|]. rewrite FRS3. cbn. lia. }
  { split; [discriminate|]. rewrite ESPA, (unsigned_lit usp) by ul. cbn [uw_chain]. unfold ZHC_RET_FUZZ.
    split; [ul|]. split; [clear - G_usp16; Z.div_mod_to_equations; lia|]. split; [ul|].
    exists (bv_unsigned c0). split; [pose proof (bv_unsigned_in_range 64 c0) as R; change (bv_modulus 64) with (2^64) in R; lia|].
    rewrite Z_to_bv_bv_unsigned. split; [| exact G_c0]. pose proof (SAV16 _ _ _ _ _ _ _ _ FP12) as X. rewrite G_ra in X. exact X. }
  { rewrite LV3. cbn [length]. unfold LIVE_MAX. lia. }
  { pose proof CR3 as X. rewrite CR2, CR1 in X. unfold mcost, ZHC_C2_COST, ZHC_U2_COST, ZCA_BLK_COST, ZA_DEFL_COSTC, ZA_INFL_COSTC, ZA_END_COST in *.
    destruct (cl <=? 64512); destruct (n3 <=? 64512); ul. }
  intros cf14 (Σ4 & Hc14 & LV4 & FRS4 & SP4 & CR4).
  destruct (ASTA_unpack RT Σ4 _ _ cf14 Hc14) as (ms14 & (m14 & RS14 & (ART14 & MI14 & ST14) & PRES14 & Decoded) & Hc14'). clear Hc14.
  apply Codec.expand_size in Decoded.
  destruct Decoded as (BU14 & [_ ULEN] & ULR & F96_14).
  change (zlength uout <= n3) in ULEN.
  destruct RS14 as (g0' & g1' & g2' & k1' & k2' & k3' & k4' & k5' & k6' & k7' & g3' & g4' & g5' & g6' & F14 & fc14 & ->).
  rewrite ESPA in ST14, PRES14. rewrite LV3, FRS3 in PRES14. rewrite LV3 in LV4. rewrite FRS3 in FRS4. rewrite SP3 in SP4.
  assert (AG14 : forall P : Z -> Prop, (forall x, P x -> aclient ((p2, n3) :: (p1, cl) :: live0) [(Fr, 1%nat)] spa x /\ ~ (p2 <= x < p2 + n3) /\ ~ (Fr + 96 <= x < Fr + 104)) -> agree_on P m12 m14).
  { intros P HP. apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES14). intros x Hx. destruct (HP x Hx) as (X1 & X2 & X3). split; [exact X1|]. cbn [outside]. split; [exact X2|]. split; [clear - X3; lia| exact I]. }
  apply Hk. right. exists Σ4, m14, p1, p2, out, uout, tout, rc, ulen, rc2, j32.
  split. { apply (ASTA_conseq RT Σ4 _ _ _ cf14 Hc14'). intros ms <-. unfold FZS. do 16 eexists. reflexivity. }
  split; [exact ART14|]. split; [exact MI14|]. split; [exact ST14|]. split; [exact LV4|]. split; [exact FRS4|]. split; [exact SP4|].
  split. { rewrite CR2, CR1 in CR3. clear - CR0 CR3 CR4. lia. }
  split. { apply (FZP_agree m12 m14 _ _ _ _ _ _ _ FP12). apply AG14. intros x Hx. split; [exact (FZPF_client _ x Hx)|]. split; [exact (FZPF_not_chunk p2 n3 x AP2 Hx)| pose proof (FZPF_not_locals x Hx); lia]. }
  split. { unfold fz_sh1 in *. tr2 SH12 AG14. split; [exact (sh_client _ _ Hx)|]. destruct AP2 as (_ & _ & _ & A3 & A4). pose proof SEPH. lia. }
  split. { apply (agree_trans _ m0 m12 m14 CP12). apply AG14. intros x Hx. split; [exact (cpx_client _ x L2SUB Hx)|].
           split; [exact (cpx_not_chunk Σ3 m12 p2 n3 [] ((p1, cl) :: live0) x ART12 LV3 ltac:(intros e He; apply in_cons; exact He) AP2 Hx)| pose proof (cpx_not_frame x Hx); lia]. }
  split. { tr2 F32_12 AG14. split; [apply loc_client; lia|]. destruct AP2 as (_ & _ & _ & A3 & A4). lia. }
  split. { tr2 F64_12 AG14. split; [apply loc_client; lia|]. destruct AP2 as (_ & _ & _ & A3 & A4). lia. }
  split; [exact F96_14|]. split; [exact AP1|]. split; [exact AP2|]. split; [exact DJ12|]. split; [exact P1A|]. split; [exact P2A|].
  split. { apply (bytes_at_agree asegs m12 m14 _ _ BO12). apply AG14. intros x Hx. rewrite to_bytes_lengthC, zstore_length_nat in Hx. unfold zrepeat in Hx. rewrite repeat_length in Hx.
           split; [apply (chunk_client _ p1 cl); [apply in_cons; left; reflexivity| lia]|]. destruct AP1 as (_ & _ & _ & A3 & A4). lia. }
  split; [exact BU14|]. split; [exact EC2|]. split; [exact EU2|].
  split; [exact OFB|]. split; [exact OLEN|]. split; [exact TOUT|]. split; [exact ULEN| exact ULR].
Qed.

Definition MIDI (Σ : rts RT) (m : mem) (lk : list (Z * Z)) (p1 p2 : Z) (v56 : word) (sh : list cell) : Prop :=
  ART RT Σ m /\ mem_inv asegs m /\ stk asegs m lo spa
  /\ rt_live RT Σ = lk ++ [(p2, n3); (p1, cl)] ++ live0 /\ rt_frames RT Σ = [(Fr, 1%nat)] /\ rt_sp0 RT Σ = sp00
  /\ FZP m (wz cmz) (wz (Fr + 96)) (wz p2) (wz b2) v56 (D + 3) n3 /\ rw_cells asegs m (shad Fr) sh /\ agree_on CPX m0 m
  /\ apart p1 cl /\ apart p2 n3 /\ (p1 + cl <= p2 \/ p2 + n3 <= p1) /\ p1 mod 16 = 0 /\ p2 mod 16 = 0.

Lemma fz_cmp_cps : forall (Σ : rts RT) (m : mem) (p1 p2 : Z) (out uout : list Z) (j32 : list byte) (tout ulen : Z)
    (t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc,
  MIDI Σ m [] p1 p2 (wz b0) fz_sh1 ->
  rw_cells asegs m (Fr + 32) [CB 8 j32] -> rw_cells asegs m (Fr + 64) [C8 (wz tout)] -> rw_cells asegs m (Fr + 96) [C8 (wz ulen)] ->
  bytes_at asegs m p1 (to_bytes (zstore (zrepeat 0 cl) 0 out)) ->
  bytes_at asegs m p2 (to_bytes (zstore (zrepeat 0 n3) 0 uout)) -> zlength uout <= n3 ->
  cps asegs (ASTA RT Σ PMc (eq (FZS (wz 0x84f70) (wz 0x84f5c) t0 t1 t2 a0 a1 (wz n3) a3 a4 a5 a6 a7
                                    (wz Fr) (wz p1) (wz ZHC_DATALEN_HI) (wz cl) (wz ZHC_DATA_HI) (wz (-4)) (wz (Fr + 64)) (wz SHB) t3 t4 t5 t6 F fc m)))
    (fun c => exists (v : word) (m' : mem),
       ASTA RT Σ PMc (fun ms => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc,
           ms = FZS (ret_pc (wz 0x84f7c)) (wz 0x84f7c) t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7
                  (wz Fr) (wz p1) (wz ZHC_DATALEN_HI) (wz cl) (wz ZHC_DATA_HI) (wz (-4)) (wz (Fr + 64)) (wz SHB) t3 t4 t5 t6 F fc m') c
       /\ (v = wz 0 <-> skipn 3 bs = to_bytes (zstore (zrepeat 0 n3) 0 uout))
       /\ MIDI Σ m' [] p1 p2 (wz b0) fz_sh1
       /\ rw_cells asegs m' (Fr + 32) [CB 8 j32] /\ rw_cells asegs m' (Fr + 64) [C8 (wz tout)] /\ rw_cells asegs m' (Fr + 96) [C8 (wz ulen)]
       /\ bytes_at asegs m' p1 (to_bytes (zstore (zrepeat 0 cl) 0 out))
       /\ bytes_at asegs m' p2 (to_bytes (zstore (zrepeat 0 n3) 0 uout))).
Proof using ALLG.
  intros Σ m p1 p2 out uout j32 tout ulen t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    (ART0 & MI0 & ST0 & LV0 & FRS0 & SP0 & FP0 & SH0 & CP0 & AP1 & AP2 & DJ12 & P1A & P2A) F32 F64 F96 BO BU ULEN T c Hc Hk.
  pose proof G_NR as NR. pose proof W_D as (D0 & DLO & D47). destruct G_pay as (pp & pk & PIN & PLO & PHI).
  pose proof (MST := PMfd_mat_stable F0 fs0). assert (ESPA : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; ul). cbn [app] in LV0.
  pose proof FP0 as ((_ & SLv & _) & _ & STAT0).
  pose proof (proj1 (rw_cells_app m (spa + 24) [C8 (wz cmz); C8 (wz (Fr + 96))] [C8 (wz p2); C8 (wz b2); C8 (wz b0)]) SLv) as [_ SLR]. cbn [cells_size csize Nat.add] in SLR.
  pose proof (proj1 (rw_cells_app m (spa + 24 + Z.of_nat 16) [C8 (wz p2)] [C8 (wz b2); C8 (wz b0)]) SLR) as [SL40 _].
  replace (spa + 24 + Z.of_nat 16) with (spa + 40) in SL40 by lia.
  pose proof (fz_wI usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU D n cl p1 p2 t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m D0 D47 STAT0 (proj1 SL40) MI0) as W.
  fold n3 in W. unfold FZS in Hc. to_cps RT AF W c Hc Σ MST. intros cf1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & -> & Hc1'). clear Hc1 Hc.

  pose proof (pay_of_cpx m CP0) as BD. destruct bs_bytes3 as (r & EBS & ER).
  assert (BD3 : bytes_at asegs m (D + 3) (skipn 3 bs)).
  { rewrite EBS in BD. change (Z_to_bv 8 b0 :: Z_to_bv 8 b1 :: Z_to_bv 8 b2 :: r) with ([Z_to_bv 8 b0; Z_to_bv 8 b1; Z_to_bv 8 b2] ++ r) in BD.
    apply bytes_at_app in BD as [_ BD]. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ] in BD. rewrite <- ER. exact BD. }
  assert (L3 : Z.of_nat (length (skipn 3 bs)) = n3) by (rewrite length_skipn; pose proof G_bs; pose proof G_n; unfold n3; ul).
  unfold e_bcmp_zc in Hc1'.
  apply (zcn_bcmp RT NEEDS Σ PMc (wz 0x84f7c) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz (D + 3)) (wz p2) (wz n3) a3 a4 a5 a6 a7
           (wz Fr) (wz p1) (wz ZHC_DATALEN_HI) (wz cl) (wz ZHC_DATA_HI) (wz (-4)) (wz (Fr + 64)) (wz (shad Fr)) (wz Fr) (wz SHB) t3 t4 t5 t6 F fc m
           (D + 3) p2 (skipn 3 bs) (to_bytes (zstore (zrepeat 0 n3) 0 uout)) lo (PMfd_fdfs_only _ _) MST eq_refl eq_refl ltac:(rewrite L3; reflexivity) eq_refl);
    try assumption.
  { rewrite to_bytes_lengthC, zstore_length_nat. unfold zrepeat. rewrite repeat_length, length_skipn. pose proof G_bs. pose proof G_n. unfold n3. ul. }
  { rewrite L3. ul. }
  { rewrite L3. split; [| left; unfold n3; lia]. intros _. split.
    - apply (acc_sub asegs m pp pk); [exact (proj2 (af_acc_live RT AF Σ m pp pk ART0 ltac:(rewrite LV0; apply in_cons, in_cons; exact PIN)))| lia| unfold n3; lia].
    - left. exists pp, pk. split; [rewrite LV0; apply in_cons, in_cons; exact PIN| unfold n3; lia]. }
  { rewrite L3. destruct AP2 as (_ & A1 & _). split; [| left; lia]. intros _. split.
    - exact (proj2 (af_acc_live RT AF Σ m p2 n3 ART0 ltac:(rewrite LV0; left; reflexivity))).
    - left. exists p2, n3. split; [rewrite LV0; left; reflexivity| lia]. }
  { exact (COK Σ m ST0 SP0). }
  intros cf2 (v & Hc2).
  destruct (ASTA_unpack RT Σ _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & CMP) & Hc2'). clear Hc2.
  destruct RS2 as (g0 & g1 & g2 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & g3 & g4 & g5 & g6 & F2 & fc2 & ->).
  rewrite ESPA in ST2, PRES2. rewrite LV0, FRS0 in PRES2.
  assert (AG2 : forall P : Z -> Prop, (forall x, P x -> aclient ([(p2, n3); (p1, cl)] ++ live0) [(Fr, 1%nat)] spa x) -> agree_on P m m2).
  { intros P HP. apply (agree_of_pres_ex _ _ _ _ _ _ _ _ PRES2). intros x Hx. split; [exact (HP x Hx)| lia]. }
  assert (L2SUB : forall e, In e live0 -> In e ([(p2, n3); (p1, cl)] ++ live0)) by (intros e He; apply in_cons, in_cons; exact He).
  apply Hk. exists v, m2. split. { apply (ASTA_conseq RT Σ _ _ _ cf2 Hc2'). intros ms <-. unfold FZS. do 16 eexists. reflexivity. }
  split; [exact CMP|].
  split. { split; [exact ART2|]. split; [exact MI2|]. split; [exact ST2|]. split; [exact LV0|]. split; [exact FRS0|]. split; [exact SP0|].
           split; [apply (FZP_agree m m2 _ _ _ _ _ _ _ FP0); apply AG2; intros x Hx; exact (FZPF_client _ x Hx)|].
           split; [unfold fz_sh1 in *; tr2 SH0 AG2; exact (sh_client _ _ Hx)|].
           split; [apply (agree_trans _ m0 m m2 CP0); apply AG2; intros x Hx; exact (cpx_client _ x L2SUB Hx)|].
           split; [exact AP1|]. split; [exact AP2|]. split; [exact DJ12|]. split; [exact P1A| exact P2A]. }
  split; [tr2 F32 AG2; apply loc_client; lia|]. split; [tr2 F64 AG2; apply loc_client; lia|]. split; [tr2 F96 AG2; apply loc_client; lia|].
  split.
  - apply (bytes_at_agree asegs m m2 _ _ BO). apply AG2. intros x Hx. rewrite to_bytes_lengthC, zstore_length_nat in Hx. unfold zrepeat in Hx. rewrite repeat_length in Hx.
    apply (chunk_client _ p1 cl); [apply in_cons; left; reflexivity| lia].
  - apply (bytes_at_agree asegs m m2 _ _ BU). apply AG2. intros x Hx. rewrite to_bytes_lengthC, zstore_length_nat in Hx. unfold zrepeat in Hx. rewrite repeat_length in Hx.
    apply (chunk_client _ p2 n3); [left; reflexivity| lia].
Qed.

Lemma fz_back_cps : forall (Σ : rts RT) (m : mem) (p1 p2 : Z) (out : list Z) (j32 : list byte) (tout ulen : Z)
    (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s7v s8v : word) F fc,
  MIDI Σ m [] p1 p2 (wz b0) fz_sh1 ->
  rw_cells asegs m (Fr + 32) [CB 8 j32] -> rw_cells asegs m (Fr + 64) [C8 (wz tout)] -> rw_cells asegs m (Fr + 96) [C8 (wz ulen)] ->
  bytes_at asegs m p1 (to_bytes (zstore (zrepeat 0 cl) 0 out)) -> Forall (fun c => 0 <= c < 256) out -> zlength out = tout -> 0 <= tout <= cl ->
  C0 - 1 - mcost cl - mcost n3 - ZHC_C2_COST - ZHC_U2_COST <= rt_credit RT Σ -> Z.of_nat (length live0) + FUZZ_LIVE <= LIVE_MAX ->
  cps asegs (ASTA RT Σ PMc (eq (FZS (wz 0x84f80) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                                    (wz Fr) (wz p1) (wz ZHC_DATALEN_HI) (wz cl) (wz ZHC_DATA_HI) s7v s8v (wz SHB) t3 t4 t5 t6 F fc m)))
    (EPIQ [] (rt_credit RT Σ - mcost (n3 + 2) - ZHC_U2_COST)).
Proof using ALLG.
  intros Σ m p1 p2 out j32 tout ulen x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s7v s8v F fc
    (ART0 & MI0 & ST0 & LV0 & FRS0 & SP0 & FP0 & SH0 & CP0 & AP1 & AP2 & DJ12 & P1A & P2A) F32 F64 F96 BO OFB OLEN TOUT CR0 LMAX T c Hc Hk.
  zwrap G_Fhi. zwrap DJ12.
  assert (LIVEMAX : Z.of_nat (length live0) + 16 <= 64) by (unfold FUZZ_LIVE, LIVE_MAX in LMAX; exact LMAX). clear LMAX.
  pose proof G_NR as NR. pose proof CLR as CR. pose proof CLTOP as (CT1 & CT2 & CT3). pose proof W_D as (D0 & DLO & D47). pose proof b_range as (B0 & B1 & B2).
  pose proof G_n as GN. unfold ZC_MIN in GN. destruct G_pay as (pp & pk & PIN & PLO & PHI). pose proof cmz_range as CMR.
  pose proof (MST := PMfd_mat_stable F0 fs0). assert (ESPA : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; ul). cbn [app] in LV0.
  assert (CRN : 17179869184 - 1 - mcost cl - mcost n3 - ZHC_C2_COST - ZHC_U2_COST <= rt_credit RT Σ) by (unfold FUZZ_COST in G_C0; cbn in G_C0; clear - CR0 G_C0; lia).
  assert (SAV16 : forall mm vv24 vv32 vv40 vv48 vv56 sdd snn, FZP mm vv24 vv32 vv40 vv48 vv56 sdd snn -> rw_cells asegs mm (usp + -16) [C8 c0; C8 cra]).
  { intros mm vv24 vv32 vv40 vv48 vv56 sdd snn ((_ & _ & _ & _ & _ & SAVm) & _). unfold fz_saved in SAVm.
    apply (rw_cells_app mm (usp + -104) [C8 c11; C8 c10; C8 c9; C8 c8; C8 c7; C8 c6; C8 c5; C8 c4; C8 c3; C8 c2; C8 c1] [C8 c0; C8 cra]) in SAVm as [_ X].
    cbn [cells_size csize Nat.add] in X. replace (usp + -104 + Z.of_nat 88) with (usp + -16) in X by lia. exact X. }

  pose proof (fz_wL usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU D n cl p1 j32 x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7v s8v t3 t4 t5 t6 F fc m
                ltac:(ul) D0 D47 SH0 F32 (proj2 (proj2 FP0)) MI0) as W.
  fold n3 in W. unfold FZS in Hc. to_cps RT AF W c Hc Σ MST. intros cf1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & -> & MU1 & WM1 & MI1 & SH1 & F32_1 & _) & Hc1'). clear Hc1 Hc.
  assert (AG1 : agree_on (fun x => ~ (shad Fr <= x < shad Fr + 16) /\ ~ (Fr + 32 <= x < Fr + 40)) m m1).
  { apply (agree_of_munch _ _ _ _ MU1). intros x [X1 X2]. cbn [outside]. split; [exact X1|]. split; [exact X2| exact I]. }
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 spa ART0); [rewrite SP0; ul| | exact WM1]. intros a Ha. apply AG1. rewrite FRS0 in Ha.
    split; intros Hin; apply Ha; [exact (sh_client _ _ Hin)| apply loc_client; lia]. }
  assert (ST1 : stk asegs m1 lo spa) by (apply (stk_agree_nw asegs m m1 _ _ ST0); eapply agree_sub; [exact AG1|]; intros x Hx; pose proof SHLO; ul).
  assert (FP1 : FZP m1 (wz cmz) (wz (Fr + 96)) (wz p2) (wz b2) (wz b0) (D + 3) n3).
  { apply (FZP_agree m m1 _ _ _ _ _ _ _ FP0). eapply agree_sub; [exact AG1|]. intros x Hx. split; [exact (FZPF_not_shadow x Hx)| pose proof (FZPF_not_locals x Hx); lia]. }
  assert (CP1 : agree_on CPX m0 m1).
  { apply (agree_trans _ m0 m m1 CP0). eapply agree_sub; [exact AG1|]. intros x Hx. pose proof (cpx_not_frame x Hx). lia. }
  assert (BO1 : bytes_at asegs m1 p1 (to_bytes (zstore (zrepeat 0 cl) 0 out))).
  { apply (bytes_at_agree asegs m m1 _ _ BO). eapply agree_sub; [exact AG1|]. intros x Hx. rewrite to_bytes_lengthC, zstore_length_nat in Hx. unfold zrepeat in Hx. rewrite repeat_length in Hx.
    destruct AP1 as (_ & _ & _ & A3 & A4). lia. }
  try clear AG1; try clear MU1; try clear WM1; try clear ART0; try clear MI0; try clear ST0; try clear FP0; try clear SH0; try clear CP0; try clear BO; try clear F32; try clear F64; try clear F96; try clear m.

  unfold e_malloc_zc in Hc1'.
  apply (zcn_malloc RT NEEDS Σ PMc (wz 0x84fa8) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz (n3 + 2)) a1 a2 a3 a4 a5 a6 a7
           (wz Fr) (wz p1) (wz ZHC_DATALEN_HI) (wz cl) (wz ZHC_DATA_HI) (wz (n3 + 2)) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz SHB) t3 t4 t5 t6 F fc m1 (n3 + 2) lo
           (PMfd_fdfs_only _ _) MST); try reflexivity; try assumption.
  { ul. }
  { rewrite LV0. cbn [length]. unfold LIVE_MAX. lia. }
  { (clear - CRN NR CR; unfold mcost, ZHC_C2_COST, ZHC_U2_COST, ZCA_BLK_COST, ZA_DEFL_COSTC, ZA_INFL_COSTC, ZA_END_COST in *;
    destruct (cl <=? 64512); destruct (n3 <=? 64512); destruct (n3 + 2 <=? 64512); ul). }
  { exact (COK Σ m1 ST1 SP0). }
  { (apply (UNW m1 0x84fa8 ltac:(lia)); [unfold SITE_TRACES, e_fuzz_ret; apply in_or_app; right; cbn; tauto| exact (SAV16 _ _ _ _ _ _ _ _ FP1)]). }
  intros cf2 (Σ5 & p3 & Hc2 & LV5 & FRS5 & SP5 & CR5 & P30 & P3A & P3T).
  destruct (ASTA_unpack RT Σ5 _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & WR2 & ACC2) & Hc2'). clear Hc2 Hc1'.
  destruct RS2 as (g0 & g1 & g2 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & g3 & g4 & g5 & g6 & F2 & fc2 & ->).
  rewrite ESPA in ST2, PRES2. rewrite LV0, FRS0 in PRES2. rewrite LV0 in LV5. rewrite FRS0 in FRS5. rewrite SP0 in SP5.
  assert (AG2 : forall P : Z -> Prop, (forall x, P x -> aclient ([(p2, n3); (p1, cl)] ++ live0) [(Fr, 1%nat)] spa x) -> agree_on P m1 m2) by (intros P HP; exact (agree_of_pres _ _ _ _ _ _ PRES2 HP)).
  assert (L2SUB : forall e, In e live0 -> In e ([(p2, n3); (p1, cl)] ++ live0)) by (intros e He; apply in_cons, in_cons; exact He).
  assert (L3SUB : forall e, In e live0 -> In e ((p3, n3 + 2) :: [(p2, n3); (p1, cl)] ++ live0)) by (intros e He; apply in_cons, in_cons, in_cons; exact He).
  assert (FP2 : FZP m2 (wz cmz) (wz (Fr + 96)) (wz p2) (wz b2) (wz b0) (D + 3) n3) by (apply (FZP_agree m1 m2 _ _ _ _ _ _ _ FP1); apply AG2; intros x Hx; exact (FZPF_client _ x Hx)).
  assert (SH2 : rw_cells asegs m2 (shad Fr) fz_sh2) by (unfold fz_sh2 in *; tr2 SH1 AG2; exact (sh_client _ _ Hx)).
  assert (F32_2 : rw_cells asegs m2 (Fr + 32) [C8 (wz cl)]) by (tr2 F32_1 AG2; apply loc_client; lia).
  assert (CP2 : agree_on CPX m0 m2) by (apply (agree_trans _ m0 m1 m2 CP1); apply AG2; intros x Hx; exact (cpx_client _ x L2SUB Hx)).
  assert (BO2 : bytes_at asegs m2 p1 (to_bytes (zstore (zrepeat 0 cl) 0 out))).
  { apply (bytes_at_agree asegs m1 m2 _ _ BO1). apply AG2. intros x Hx. rewrite to_bytes_lengthC, zstore_length_nat in Hx. unfold zrepeat in Hx. rewrite repeat_length in Hx.
    apply (chunk_client _ p1 cl); [apply in_cons; left; reflexivity| lia]. }
  assert (AP3 : apart p3 (n3 + 2)) by (apply (chunk_apart Σ5 m2 p3 (n3 + 2) ART2 FRS5 SP5); rewrite LV5; left; reflexivity).
  assert (DJ3 : (p3 + (n3 + 2) <= pp \/ pp + pk <= p3) /\ (p3 + (n3 + 2) <= p1 \/ p1 + cl <= p3) /\ (p3 + (n3 + 2) <= p2 \/ p2 + n3 <= p3)).
  { pose proof (fun q k H => af_live_disj RT AF Σ5 m2 p3 (n3 + 2) q k [] ([(p2, n3); (p1, cl)] ++ live0) ART2 ltac:(rewrite LV5; reflexivity) H) as DJ.
    split; [apply (DJ pp pk); apply L2SUB; exact PIN|]. split; [apply (DJ p1 cl); apply in_cons; left; reflexivity| apply (DJ p2 n3); left; reflexivity]. }
  zwrap DJ3.
  try clear PRES2; try clear AG2; try clear WM2; try clear ART1; try clear MI1; try clear ST1; try clear FP1; try clear SH1; try clear F32_1; try clear CP1; try clear BO1; try clear m1.

  pose proof FP2 as (_ & _ & STAT2).
  pose proof (fz_wM usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU D n cl p1 p3 g0 g1 g2 k1 k2 k3 k4 k5 k6 k7 g3 g4 g5 g6 F2 fc2 m2
                P30 ltac:(ul) D0 D47 STAT2 MI2) as W.
  fold n3 in W. to_cps RT AF W cf2 Hc2' Σ5 MST. intros cf3 Hc3.
  destruct (ASTA_unpack RT Σ5 _ _ cf3 Hc3) as (ms3 & -> & Hc3'). clear Hc3 Hc2'.

  pose proof (pay_of_cpx m2 CP2) as BD. destruct bs_bytes3 as (r & EBS & ER).
  assert (BD3 : bytes_at asegs m2 (D + 3) (skipn 3 bs)).
  { rewrite EBS in BD. change (Z_to_bv 8 b0 :: Z_to_bv 8 b1 :: Z_to_bv 8 b2 :: r) with ([Z_to_bv 8 b0; Z_to_bv 8 b1; Z_to_bv 8 b2] ++ r) in BD.
    apply bytes_at_app in BD as [_ BD]. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ] in BD. rewrite <- ER. exact BD. }
  assert (L3 : Z.of_nat (length (skipn 3 bs)) = n3) by (rewrite length_skipn; pose proof G_bs; pose proof G_n; unfold n3; ul).
  unfold e_asan_memcpy_zc in Hc3'.
  apply (zcn_memcpy RT NEEDS Σ5 PMc (wz 0x84fc0) (wz spa) gp (wz TP_A) g0 g1 g2 (wz usp) (wz spa) (wz (p3 + 2)) (wz (D + 3)) (wz n3) k3 k4 k5 k6 k7
           (wz Fr) (wz p1) (wz ZHC_DATALEN_HI) (wz p3) (wz ZHC_DATA_HI) (wz (n3 + 2)) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz SHB) g3 g4 g5 g6 F2 fc2 m2
           (p3 + 2) (D + 3) (skipn 3 bs) lo (PMfd_fdfs_only _ _) MST eq_refl eq_refl ltac:(rewrite L3; reflexivity)); try assumption.
  { ul. }
  { lia. }
  { rewrite L3. ul. }
  { rewrite L3. split; [| left; unfold n3; lia]. intros _. split.
    - apply (acc_sub asegs m2 pp pk); [exact (proj2 (af_acc_live RT AF Σ5 m2 pp pk ART2 ltac:(rewrite LV5; apply L3SUB; exact PIN)))| lia| unfold n3; lia].
    - left. exists pp, pk. split; [rewrite LV5; apply L3SUB; exact PIN| unfold n3; lia]. }
  { rewrite L3. split; [| split].
    - intros _. split; [apply (acc_sub asegs m2 p3 (n3 + 2)); [exact ACC2| lia| lia]|]. left. exists p3, (n3 + 2). split; [rewrite LV5; left; reflexivity| lia].
    - intros i Hi. rewrite LV5, FRS5, ESPA. apply (chunk_client _ p3 (n3 + 2)); [left; reflexivity| lia].
    - apply (wr_at_sub m2 p3 (n3 + 2)); [exact WR2| lia| lia| lia]. }
  { rewrite L3. unfold zhold in DJ3. destruct DJ3 as (X & _ & _). clear - X PLO PHI NR. unfold n3 in *. lia. }
  { exact (COK Σ5 m2 ST2 SP5). }
  intros cf4 Hc4.
  destruct (ASTA_unpack RT Σ5 _ _ cf4 Hc4) as (ms4 & (m4 & RS4 & (ART4 & MI4 & WM4 & ST4) & PRES4 & CPY4) & Hc4'). clear Hc4 Hc3'.
  destruct RS4 as (g0' & g1' & g2' & k1' & k2' & k3' & k4' & k5' & k6' & k7' & g3' & g4' & g5' & g6' & F4 & fc4 & ->).
  rewrite ESPA in ST4, PRES4. rewrite LV5, FRS5, L3 in PRES4.
  assert (AG4 : forall P : Z -> Prop, (forall x, P x -> aclient ((p3, n3 + 2) :: [(p2, n3); (p1, cl)] ++ live0) [(Fr, 1%nat)] spa x /\ ~ (p3 + 2 <= x < p3 + 2 + n3)) -> agree_on P m2 m4).
  { intros P HP. exact (agree_of_pres_ex _ _ _ _ _ _ _ _ PRES4 HP). }
  assert (FP4 : FZP m4 (wz cmz) (wz (Fr + 96)) (wz p2) (wz b2) (wz b0) (D + 3) n3).
  { apply (FZP_agree m2 m4 _ _ _ _ _ _ _ FP2). apply AG4. intros x Hx. split; [exact (FZPF_client _ x Hx)| pose proof (FZPF_not_chunk p3 (n3 + 2) x AP3 Hx); lia]. }
  assert (SH4 : rw_cells asegs m4 (shad Fr) fz_sh2) by (unfold fz_sh2 in *; tr2 SH2 AG4; split; [exact (sh_client _ _ Hx)| destruct AP3 as (_ & _ & _ & A3 & A4); clear - Hx A4 NR; lia]).
  assert (F32_4 : rw_cells asegs m4 (Fr + 32) [C8 (wz cl)]) by (tr2 F32_2 AG4; split; [apply loc_client; lia| destruct AP3 as (_ & _ & _ & A3 & A4); clear - Hx A3 NR; lia]).
  assert (CP4 : agree_on CPX m0 m4).
  { apply (agree_trans _ m0 m2 m4 CP2). apply AG4. intros x Hx. split. exact (cpx_client _ x L3SUB Hx).
    pose proof (cpx_not_chunk Σ5 m2 p3 (n3 + 2) [] ([(p2, n3); (p1, cl)] ++ live0) x ART2 LV5 L2SUB AP3 Hx) as X. clear - X NR; lia. }
  assert (BO4 : bytes_at asegs m4 p1 (to_bytes (zstore (zrepeat 0 cl) 0 out))).
  { apply (bytes_at_agree asegs m2 m4 _ _ BO2). apply AG4. intros x Hx. rewrite to_bytes_lengthC, zstore_length_nat in Hx. unfold zrepeat in Hx. rewrite repeat_length in Hx.
    unfold zhold in DJ3. destruct DJ3 as (_ & DJ31 & _). split; [apply (chunk_client _ p1 cl); [apply in_cons, in_cons; left; reflexivity| clear - Hx; lia]| clear - Hx DJ31 NR; lia]. }
  pose proof (af_acc_live RT AF Σ5 m4 p3 (n3 + 2) ART4 ltac:(rewrite LV5; left; reflexivity)) as [WR4 ACC4].
  try clear PRES4; try clear AG4; try clear WM4; try clear ART2; try clear MI2; try clear ST2; try clear FP2; try clear SH2; try clear F32_2; try clear CP2; try clear BO2; try clear WR2; try clear ACC2; try clear STAT2; try clear BD; try clear m2.

  destruct (acc_byte m4 p3 (n3 + 2) 0 ACC4 ltac:(lia)) as (sb0 & SB0 & OK0). rewrite Z.add_0_r in SB0, OK0.
  pose proof FP4 as ((S0 & SL & S1 & S80 & S2 & SAV) & HDR & STAT4).
  pose proof (proj1 (rw_cells_app m4 (spa + 24) [C8 (wz cmz)] [C8 (wz (Fr + 96)); C8 (wz p2); C8 (wz b2); C8 (wz b0)]) SL) as [SL24 SLR]. cbn [cells_size csize Nat.add] in SLR.
  pose proof (proj1 (rw_cells_app m4 (spa + 24 + Z.of_nat 8) [C8 (wz (Fr + 96)); C8 (wz p2)] [C8 (wz b2); C8 (wz b0)]) SLR) as [_ SLR2]. cbn [cells_size csize Nat.add] in SLR2.
  pose proof (proj1 (rw_cells_app m4 (spa + 24 + Z.of_nat 8 + Z.of_nat 16) [C8 (wz b2)] [C8 (wz b0)]) SLR2) as [SL48 _].
  replace (spa + 24 + Z.of_nat 8 + Z.of_nat 16) with (spa + 48) in SL48 by lia.
  assert (P347 : 0 < p3 < 2^47) by ul.
  pose proof (fz_wN usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU p3 sb0 g0' g1' g2' (wz (p3 + 2)) k1' k2' k3' k4' k5' k6' k7'
                (wz Fr) (wz p1) (wz ZHC_DATALEN_HI) (wz ZHC_DATA_HI) (wz (n3 + 2)) (wz (Fr + 32)) g3' g4' g5' g6' F4 fc4 m4 P347 SB0 OK0 MI4) as W.
  to_cps RT AF W cf4 Hc4' Σ5 MST. intros cf5 Hc5.
  destruct (ASTA_unpack RT Σ5 _ _ cf5 Hc5) as (ms5 & (q0 & q1 & ->) & Hc5'). clear Hc5 Hc4'.
  destruct (wr_at_rw_CB m4 p3 2 (wr_at_sub m4 p3 (n3 + 2) p3 2 WR4 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jc & JC).
  apply (rw_cells_split_CB asegs _ _ [] 2 _ [] [1; 1]%nat) in JC; [| reflexivity]. cbn [mk_CB_cells app] in JC.
  apply (rw_cells_app m4 p3 [CB 1 (firstn 1 jc)] [CB 1 (firstn 1 (skipn 1 jc))]) in JC as [JC0 JC1]. cbn [cells_size csize Nat.add] in JC1.
  destruct (rw_CB1_C1 m4 _ _ JC0) as (jb0 & CB0). destruct (rw_CB1_C1 m4 _ _ JC1) as (jb1 & CB1). clear JC0 JC1 jc.
  pose proof AP3 as (A30 & A31 & A32 & A33 & A34). zwrap A32. zwrap A33. zwrap A34.
  pose proof (fz_wO usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU p3 b2 cmz jb0 g0' g1' g2' q0 q1 k2' k3' k4' k5' k6' k7'
                (wz Fr) (wz p1) (wz ZHC_DATALEN_HI) (wz ZHC_DATA_HI) (wz (n3 + 2)) (wz (Fr + 32)) (wz SHB) g3' g4' g5' g6' F4 fc4 m4
                P347 B2 CMR ltac:(clear - A31 G_room G_spa NR; ul) ltac:(clear - A33 NR; unfold zhold in *; lia) ltac:(clear - A34 NR; unfold zhold in *; lia) (proj1 SL24) (proj1 SL48) CB0 MI4) as W.
  to_cps RT AF W cf5 Hc5' Σ5 MST. intros cf6 Hc6.
  destruct (ASTA_unpack RT Σ5 _ _ cf6 Hc6) as (ms6 & (m6 & -> & MU6 & WM6 & MI6 & HB0) & Hc6'). clear Hc6 Hc5'.
  assert (AG6 : agree_on (fun x => x <> p3) m4 m6) by (apply (agree_of_munch _ _ _ _ MU6); intros x Hx; cbn [outside]; split; [clear - Hx; lia| exact I]).

  assert (ART6 : ART RT Σ5 m6).
  { apply (af_frame RT AF Σ5 m4 m6 spa ART4); [rewrite SP5; ul| | exact WM6]. intros a Ha. apply AG6. intros Hin. apply Ha. rewrite LV5, FRS5.
    apply (chunk_client _ p3 (n3 + 2)); [left; reflexivity| clear - Hin NR; lia]. }
  destruct (acc_byte m6 p3 (n3 + 2) 1 (proj2 (af_acc_live RT AF Σ5 m6 p3 (n3 + 2) ART6 ltac:(rewrite LV5; left; reflexivity))) ltac:(lia)) as (sb1 & SB1' & OK1).
  pose proof (fz_wP usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU p3 sb1 (wz 0x84fc0) g0' g1' g2' (wz (cmz ≪ 6)) (wz (hword_m cmz b2)) (wz (hb0_m cmz b2)) k4' k5' k6' k7'
                (wz Fr) (wz p1) (wz ZHC_DATALEN_HI) (wz p3) (wz ZHC_DATA_HI) (wz (n3 + 2)) (wz (Fr + 32)) g3' g4' g5' g6' F4 fc4 m6 P30 ltac:(lia) SB1' OK1 MI6) as W.
  to_cps RT AF W cf6 Hc6' Σ5 MST. intros cf7 Hc7.
  destruct (ASTA_unpack RT Σ5 _ _ cf7 Hc7) as (ms7 & (q2 & q3 & ->) & Hc7'). clear Hc7 Hc6'.

  assert (CB1' : rw_cells asegs m6 (p3 + 1) [C1 jb1]) by (tr1 CB1 AG6; lia).

  pose proof (fz_wQ usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU n p1 p3 b2 cmz jb1 g0' g1' g2' q2 q3 k5' k6' k7' g3' g4' g5' g6' F4 fc4 m6
                P30 ltac:(lia) B2 CMR ltac:(clear - A31 G_room G_spa NR; ul) ltac:(clear - A33 NR; unfold zhold in *; lia) ltac:(clear - A34 NR; unfold zhold in *; lia) CB1' MI6) as W.
  fold n3 in W. to_cps RT AF W cf7 Hc7' Σ5 MST. intros cf8 Hc8.
  destruct (ASTA_unpack RT Σ5 _ _ cf8 Hc8) as (ms8 & (m8 & -> & MU8 & WM8 & MI8 & HB1) & Hc8'). clear Hc8 Hc7'.
  assert (AG8 : agree_on (fun x => x <> p3 + 1) m6 m8) by (apply (agree_of_munch _ _ _ _ MU8); intros x Hx; cbn [outside]; split; [clear - Hx; lia| exact I]).
  assert (AG48 : agree_on (fun x => ~ (p3 <= x < p3 + 2)) m4 m8).
  { apply (agree_trans _ m4 m6 m8); [eapply agree_sub; [exact AG6|]| eapply agree_sub; [exact AG8|]]; intros x Hx; cbv beta in *; clear - Hx; lia. }
  assert (ART8 : ART RT Σ5 m8).
  { apply (af_frame RT AF Σ5 m4 m8 spa ART4); [rewrite SP5; ul| | exact (wmono_trans _ _ _ _ WM6 WM8)]. intros a Ha. apply AG48. intros Hin. apply Ha. rewrite LV5, FRS5.
    apply (chunk_client _ p3 (n3 + 2)); [left; reflexivity| clear - Hin NR; lia]. }
  assert (ST8 : stk asegs m8 lo spa) by (apply (stk_agree_nw asegs m4 m8 _ _ ST4); eapply agree_sub; [exact AG48|]; intros x Hx; cbv beta; clear - Hx A31 NR; lia).
  assert (FP8 : FZP m8 (wz cmz) (wz (Fr + 96)) (wz p2) (wz b2) (wz b0) (D + 3) n3).
  { apply (FZP_agree m4 m8 _ _ _ _ _ _ _ FP4). eapply agree_sub; [exact AG48|]. intros x Hx. pose proof (FZPF_not_chunk p3 (n3 + 2) x AP3 Hx). cbv beta. clear - H NR. lia. }
  assert (SH8 : rw_cells asegs m8 (shad Fr) fz_sh2) by (unfold fz_sh2 in *; tr1 SH4 AG48; cbv beta; clear - Hx A34 NR; unfold zhold in *; lia).
  assert (F32_8 : rw_cells asegs m8 (Fr + 32) [C8 (wz cl)]) by (tr1 F32_4 AG48; cbv beta; clear - Hx A33 NR; unfold zhold in *; lia).
  assert (CP8 : agree_on CPX m0 m8).
  { apply (agree_trans _ m0 m4 m8 CP4). eapply agree_sub; [exact AG48|]. intros x Hx.
    pose proof (cpx_not_chunk Σ5 m4 p3 (n3 + 2) [] ([(p2, n3); (p1, cl)] ++ live0) x ART4 LV5 L2SUB AP3 Hx) as X. cbv beta. clear - X NR. lia. }
  assert (BO8 : bytes_at asegs m8 p1 (to_bytes (zstore (zrepeat 0 cl) 0 out))).
  { apply (bytes_at_agree asegs m4 m8 _ _ BO4). eapply agree_sub; [exact AG48|]. intros x Hx. rewrite to_bytes_lengthC, zstore_length_nat in Hx. unfold zrepeat in Hx. rewrite repeat_length in Hx.
    unfold zhold in DJ3. destruct DJ3 as (_ & DJ31 & _). cbv beta. clear - Hx DJ31 NR. lia. }
  assert (SRC8 : bytes_at asegs m8 p3 (to_bytes (zhdr_bytes cmz (Z.land b2 32) ++ datz))).
  { rewrite to_bytes_appC, to_bytes_datz. unfold cmz. rewrite <- (hdr_bytes_ok b1 b2 B1 B2). fold cmz.
    change ([Z_to_bv 8 (hb0_m cmz b2); Z_to_bv 8 (hb1_m cmz b2)] ++ skipn 3 bs) with ([Z_to_bv 8 (hb0_m cmz b2)] ++ [Z_to_bv 8 (hb1_m cmz b2)] ++ skipn 3 bs).
    apply bytes_at_app. split; [apply (bytes_at_agree asegs m6 m8 _ _ (rw_cells_bytes m6 _ _ HB0)); eapply agree_sub; [exact AG8|]; intros x Hx; cbn in Hx; cbv beta; clear - Hx; lia|].
    cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]. apply bytes_at_app. split; [exact (rw_cells_bytes m8 _ _ HB1)|].
    cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]. replace (p3 + 1 + 1) with (p3 + 2) by lia.
    apply (bytes_at_agree asegs m4 m8 _ _ CPY4). eapply agree_sub; [exact AG48|]. intros x Hx. cbv beta. clear - Hx. lia. }
  try clear AG6; try clear AG8; try clear MU6; try clear MU8; try clear WM6; try clear WM8; try clear MI4; try clear MI6; try clear ST4; try clear FP4; try clear SH4; try clear F32_4; try clear CP4; try clear BO4; try clear CPY4; try clear HB0; try clear HB1; try clear CB0; try clear CB1; try clear CB1'; try clear SB0; try clear OK0; try clear SB1'; try clear OK1; try clear ART6; try clear SL24; try clear SLR; try clear SL32; try clear SLR2; try clear SL40; try clear SL56; try clear SL56'; try clear S0; try clear SL; try clear S1; try clear S80; try clear S2; try clear SAV; try clear HDR; try clear STAT4; try clear WR4; try clear ACC4.
  try clear m6. try clear ART4. try clear m4.

  destruct (u2_pure za cl (zhdr_bytes cmz (Z.land b2 32) ++ datz)) as [[[uout2 ulen2] rc3]|] eqn:EU3.
  2:{ exfalso. apply (zo_u2C za the_zapiC_ok cl (zhdr_bytes cmz (Z.land b2 32) ++ datz)); [pose proof (zo_boundC za the_zapiC_ok n3 ltac:(ul)); unfold ZBC_MAX; fold cl in *; ul| | | exact EU3].
      - unfold zlength in *. rewrite length_app. pose proof datz_len as DLN. unfold zlength in DLN. pose proof (zhdr_bytes_ok cmz (Z.land b2 32)) as [_ HL]. unfold zlength in HL. unfold ZBC_MAX. ul.
      - apply Forall_app. split; [exact (proj1 (zhdr_bytes_ok cmz (Z.land b2 32)))| exact datz_bytes]. }
  unfold e_uncompress in Hc8'.
  apply (UNC Σ5 PMc (wz 0x85054) (wz spa) gp (wz TP_A) g0' g1' g2' (wz usp) (wz spa) (wz p1) (wz (Fr + 32)) (wz p3) (wz (n3 + 2)) q3 k5' k6' k7'
           (wz Fr) (wz p1) (wz ZHC_DATALEN_HI) (wz p3) (wz ZHC_DATA_HI) (wz (n3 + 2)) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz SHB) g3' g4' g5' g6' F4 fc4 m8
           p1 cl (Fr + 32) p3 (n3 + 2) (zhdr_bytes cmz (Z.land b2 32) ++ datz) (zstore (zrepeat 0 cl) 0 out) uout2 ulen2 rc3 lo (PMfd_fdfs_only _ _) MST
           eq_refl eq_refl eq_refl eq_refl eq_refl EU3 BO8); try assumption.
  { rewrite zstore_length. unfold zlength, zrepeat. rewrite repeat_length. lia. }
  { clear - AP1. exact (proj1 AP1). }
  { rewrite LV5. apply in_cons, in_cons. left. reflexivity. }
  { exact (zlen_of Σ5 m8 4 cl [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15))] _ FRS5 SH8 eq_refl ltac:(lia) F32_8). }
  { apply Forall_app. split; [exact (proj1 (zhdr_bytes_ok cmz (Z.land b2 32)))| exact datz_bytes]. }
  { unfold zlength in *. rewrite length_app. pose proof datz_len as DLN. unfold zlength in DLN. pose proof (zhdr_bytes_ok cmz (Z.land b2 32)) as [_ HL]. unfold zlength in HL. lia. }
  { exists p3, (n3 + 2). split; [rewrite LV5; left; reflexivity| lia]. }
  { clear - DJ3. unfold zhold in DJ3. destruct DJ3 as (_ & X & _). lia. }
  { pose proof CLR. lia. }
  { lia. }
  { split; [exact ART8|]. split; [exact MI8|]. rewrite ESPA. split; [exact ST8|]. rewrite SP5. split; [exact G_low|]. split; [ul|]. split; [ul|].
    split; [clear - G_spa32; Z.div_mod_to_equations; lia|]. split; [ul|]. rewrite FRS5. cbn. lia. }
  { split; [discriminate|]. rewrite ESPA, (unsigned_lit usp) by ul. cbn [uw_chain]. unfold ZHC_RET_FUZZ.
    split; [ul|]. split; [clear - G_usp16; Z.div_mod_to_equations; lia|]. split; [ul|].
    exists (bv_unsigned c0). split; [pose proof (bv_unsigned_in_range 64 c0) as R; change (bv_modulus 64) with (2^64) in R; lia|].
    rewrite Z_to_bv_bv_unsigned. split; [| exact G_c0]. pose proof (SAV16 _ _ _ _ _ _ _ _ FP8) as X. rewrite G_ra in X. exact X. }
  { rewrite LV5. cbn [length]. unfold LIVE_MAX. lia. }
  { clear - CRN CR5 NR CR. rewrite CR5. unfold mcost, ZHC_C2_COST, ZHC_U2_COST, ZCA_BLK_COST, ZA_DEFL_COSTC, ZA_INFL_COSTC, ZA_END_COST in *.
    destruct (cl <=? 64512); destruct (n3 <=? 64512); destruct (n3 + 2 <=? 64512); ul. }
  intros cf9 (Σ7 & Hc9 & LV7 & FRS7 & SP7 & CR7).
  destruct (ASTA_unpack RT Σ7 _ _ cf9 Hc9) as (ms9 & (m9 & RS9 & (ART9 & MI9 & ST9) & PRES9 & _ & _ & _ & F32_9) & Hc9'). clear Hc9 Hc8'.
  destruct RS9 as (h0' & h1' & h2' & i1 & i2 & i3 & i4 & i5 & i6 & i7 & h3' & h4' & h5' & h6' & F9 & fc9 & ->).
  rewrite ESPA in ST9, PRES9. rewrite LV5, FRS5 in PRES9. rewrite LV5 in LV7. rewrite FRS5 in FRS7. rewrite SP5 in SP7.
  assert (AG9 : forall P : Z -> Prop, (forall x, P x -> aclient ((p3, n3 + 2) :: [(p2, n3); (p1, cl)] ++ live0) [(Fr, 1%nat)] spa x /\ ~ (p1 <= x < p1 + cl) /\ ~ (Fr + 32 <= x < Fr + 40)) -> agree_on P m8 m9).
  { intros P HP. apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES9). intros x Hx. destruct (HP x Hx) as (X1 & X2 & X3). split; [exact X1|]. cbn [outside]. split; [exact X2|]. split; [clear - X3; lia| exact I]. }
  assert (FP9 : FZP m9 (wz cmz) (wz (Fr + 96)) (wz p2) (wz b2) (wz b0) (D + 3) n3).
  { apply (FZP_agree m8 m9 _ _ _ _ _ _ _ FP8). apply AG9. intros x Hx. split; [exact (FZPF_client _ x Hx)|].
    split; [exact (FZPF_not_chunk p1 cl x AP1 Hx)| pose proof (FZPF_not_locals x Hx); clear - H; lia]. }
  assert (SH9 : rw_cells asegs m9 (shad Fr) fz_sh2) by (unfold fz_sh2 in *; tr2 SH8 AG9; split; [exact (sh_client _ _ Hx)|]; split; [destruct AP1 as (_ & _ & _ & _ & A14); clear - Hx A14 CR; lia| pose proof SEPH; clear - Hx H; lia]).
  assert (CP9 : agree_on CPX m0 m9).
  { apply (agree_trans _ m0 m8 m9 CP8). apply AG9. intros x Hx. split; [exact (cpx_client _ x L3SUB Hx)|].
    split; [exact (cpx_not_chunk Σ5 m8 p1 cl [(p3, n3 + 2); (p2, n3)] live0 x ART8 LV5 ltac:(intros e He; exact He) AP1 Hx)|].
    pose proof (cpx_not_frame x Hx) as [X _]. clear - X. lia. }
  try clear PRES9; try clear AG9; try clear FP8; try clear SH8; try clear F32_8; try clear CP8; try clear BO8; try clear SRC8; try clear EU3; try clear MI8; try clear ST8.

  pose proof (fz_wS usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU p3 h0' h1' h2' (wint rc3) i1 i2 i3 i4 i5 i6 i7
                (wz Fr) (wz p1) (wz ZHC_DATALEN_HI) (wz ZHC_DATA_HI) (wz (n3 + 2)) (wz (Fr + 32)) (wz SHB) h3' h4' h5' h6' F9 fc9 m9) as W.
  to_cps RT AF W cf9 Hc9' Σ7 MST. intros cf10 Hc10.
  destruct (ASTA_unpack RT Σ7 _ _ cf10 Hc10) as (ms10 & -> & Hc10'). clear Hc10 Hc9'. unfold e_free_zc in Hc10'.
  assert (KPOS : forall q k, In (q, k) ((p3, n3 + 2) :: [(p2, n3); (p1, cl)] ++ live0) -> 0 < k).
  { intros q k Hin. cbn [app] in Hin. destruct Hin as [E|[E|[E|Hin]]]; [injection E as <- <-; clear - NR; lia| injection E as <- <-; clear - NR; lia| injection E as <- <-; clear - CR NR; lia| exact (proj2 (G_live0 q k Hin))]. }
  apply (zcn_free RT NEEDS Σ7 PMc (wz 0x8505c) (wz spa) gp (wz TP_A) h0' h1' h2' (wz usp) (wz spa) (wz p3) i1 i2 i3 i4 i5 i6 i7
           (wz Fr) (wz p1) (wz ZHC_DATALEN_HI) (wz p3) (wz ZHC_DATA_HI) (wz (n3 + 2)) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz SHB) h3' h4' h5' h6' F9 fc9 m9
           p3 (n3 + 2) lo (PMfd_fdfs_only _ _) MST); try reflexivity; try assumption.
  { rewrite LV7. left. reflexivity. }
  { exact (COK Σ7 m9 ST9 SP7). }
  { apply (UNW m9 0x8505c ltac:(lia)); [unfold SITE_TRACES, e_fuzz_ret; apply in_or_app; right; cbn; tauto| exact (SAV16 _ _ _ _ _ _ _ _ FP9)]. }
  intros cf11 (Σ8 & v8 & Hc11 & LV8 & FRS8 & SP8 & CR8).
  destruct (ASTA_unpack RT Σ8 _ _ cf11 Hc11) as (ms11 & (m11 & RS11 & (ART11 & MI11 & ST11) & PRES11) & Hc11'). clear Hc11 Hc10'.
  destruct RS11 as (h0 & h1 & h2 & i1' & i2' & i3' & i4' & i5' & i6' & i7' & h3 & h4 & h5 & h6 & F11 & fc11 & ->).
  assert (LV8' : rt_live RT Σ8 = [(p2, n3); (p1, cl)] ++ live0).
  { rewrite LV8, LV7. apply (live_remove_midC p3 (n3 + 2) []). cbn [app]. intros q k Hin E. subst q.
    pose proof (af_live_disj RT AF Σ7 m9 p3 (n3 + 2) p3 k [] ([(p2, n3); (p1, cl)] ++ live0) ART9 ltac:(rewrite LV7; reflexivity) Hin). pose proof (KPOS p3 k ltac:(apply in_cons; exact Hin)). clear - H H0 NR. lia. }
  clear LV8. rewrite ESPA in ST11, PRES11. rewrite LV8', FRS7 in PRES11. rewrite FRS7 in FRS8. rewrite SP7 in SP8.
  assert (AG11 : forall P : Z -> Prop, (forall x, P x -> aclient ([(p2, n3); (p1, cl)] ++ live0) [(Fr, 1%nat)] spa x) -> agree_on P m9 m11) by (intros P HP; exact (agree_of_pres _ _ _ _ _ _ PRES11 HP)).
  assert (FP11 : FZP m11 (wz cmz) (wz (Fr + 96)) (wz p2) (wz b2) (wz b0) (D + 3) n3) by (apply (FZP_agree m9 m11 _ _ _ _ _ _ _ FP9); apply AG11; intros x Hx; exact (FZPF_client _ x Hx)).
  assert (SH11 : rw_cells asegs m11 (shad Fr) fz_sh2) by (unfold fz_sh2 in *; tr2 SH9 AG11; exact (sh_client _ _ Hx)).
  assert (CP11 : agree_on CPX m0 m11) by (apply (agree_trans _ m0 m9 m11 CP9); apply AG11; intros x Hx; exact (cpx_client _ x L2SUB Hx)).
  try clear PRES11; try clear AG11; try clear ART9; try clear MI9; try clear ST9; try clear FP9; try clear SH9; try clear CP9; try clear m9.

  pose proof FP11 as ((_ & SL & _) & _ & _).
  pose proof (proj1 (rw_cells_app m11 (spa + 24) [C8 (wz cmz); C8 (wz (Fr + 96))] [C8 (wz p2); C8 (wz b2); C8 (wz b0)]) SL) as [_ SLR]. cbn [cells_size csize Nat.add] in SLR.
  pose proof (proj1 (rw_cells_app m11 (spa + 24 + Z.of_nat 16) [C8 (wz p2)] [C8 (wz b2); C8 (wz b0)]) SLR) as [SL40 _].
  replace (spa + 24 + Z.of_nat 16) with (spa + 40) in SL40 by lia.
  pose proof (fz_wT usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU p1 p2 h0 h1 h2 v8 i1' i2' i3' i4' i5' i6' i7'
                (wz Fr) (wz ZHC_DATALEN_HI) (wz p3) (wz ZHC_DATA_HI) (wz (n3 + 2)) (wz (Fr + 32)) (wz SHB) h3 h4 h5 h6 F11 fc11 m11 SH11 (proj1 SL40) MI11) as W.
  to_cps RT AF W cf11 Hc11' Σ8 MST. intros cf12 Hc12.
  destruct (ASTA_unpack RT Σ8 _ _ cf12 Hc12) as (ms12 & (m12 & -> & MU12 & WM12 & MI12 & SH12) & Hc12'). clear Hc12 Hc11' SL SLR SL40. unfold e_free_zc in Hc12'.
  assert (AG12 : agree_on (fun x => ~ (shad Fr <= x < shad Fr + 16)) m11 m12) by (apply (agree_of_munch _ _ _ _ MU12); intros x Hx; cbn [outside]; split; [exact Hx| exact I]).
  assert (ART12 : ART RT Σ8 m12).
  { apply (af_frame RT AF Σ8 m11 m12 spa ART11); [rewrite SP8; ul| | exact WM12]. intros a Ha. apply AG12. intros Hin. apply Ha. rewrite FRS8. exact (sh_client _ _ Hin). }
  assert (ST12 : stk asegs m12 lo spa) by (apply (stk_agree_nw asegs m11 m12 _ _ ST11); eapply agree_sub; [exact AG12|]; intros x Hx; pose proof SHLO; cbv beta; clear - Hx H; lia).
  assert (FP12 : FZP m12 (wz cmz) (wz (Fr + 96)) (wz p2) (wz b2) (wz b0) (D + 3) n3).
  { apply (FZP_agree m11 m12 _ _ _ _ _ _ _ FP11). eapply agree_sub; [exact AG12|]. intros x Hx. exact (FZPF_not_shadow x Hx). }
  assert (CP12 : agree_on CPX m0 m12) by (apply (agree_trans _ m0 m11 m12 CP11); eapply agree_sub; [exact AG12|]; intros x Hx; exact (proj2 (cpx_not_frame x Hx))).
  try clear AG12; try clear MU12; try clear WM12; try clear ART11; try clear MI11; try clear ST11; try clear FP11; try clear SH11; try clear CP11; try clear m11.

  apply (zcn_free RT NEEDS Σ8 PMc (wz 0x85078) (wz spa) gp (wz TP_A) h0 h1 h2 (wz usp) (wz spa) (wz p1) i1' i2' i3' i4' i5' i6' i7'
           (wz Fr) (wz p1) (wz p2) (wz p3) (wz ZHC_DATA_HI) (wz (n3 + 2)) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz SHB) h3 h4 h5 h6 F11 fc11 m12
           p1 cl lo (PMfd_fdfs_only _ _) MST); try reflexivity; try assumption.
  { rewrite LV8'. apply in_cons. left. reflexivity. }
  { exact (COK Σ8 m12 ST12 SP8). }
  { apply (UNW m12 0x85078 ltac:(lia)); [unfold SITE_TRACES, e_fuzz_ret; apply in_or_app; right; cbn; tauto| exact (SAV16 _ _ _ _ _ _ _ _ FP12)]. }
  intros cf13 (Σ9 & v9 & Hc13 & LV9 & FRS9 & SP9 & CR9).
  destruct (ASTA_unpack RT Σ9 _ _ cf13 Hc13) as (ms13 & (m13 & RS13 & (ART13 & MI13 & ST13) & PRES13) & Hc13'). clear Hc13 Hc12'.
  destruct RS13 as (h0'' & h1'' & h2'' & j1' & j2' & j3' & j4' & j5' & j6' & j7' & h3'' & h4'' & h5'' & h6'' & F13 & fc13 & ->).
  assert (LV9' : rt_live RT Σ9 = (p2, n3) :: live0).
  { rewrite LV9, LV8'. apply (live_remove_midC p1 cl [(p2, n3)]). intros q k Hin E. subst q.
    pose proof (af_live_disj RT AF Σ8 m12 p1 cl p1 k [(p2, n3)] live0 ART12 ltac:(rewrite LV8'; reflexivity) Hin). pose proof (KPOS p1 k ltac:(clear - Hin; cbn [app In] in *; tauto)). clear - H H0 CR NR. lia. }
  clear LV9. rewrite ESPA in ST13, PRES13. rewrite LV9', FRS8 in PRES13. rewrite FRS8 in FRS9. rewrite SP8 in SP9.
  assert (AG13 : forall P : Z -> Prop, (forall x, P x -> aclient ((p2, n3) :: live0) [(Fr, 1%nat)] spa x) -> agree_on P m12 m13) by (intros P HP; exact (agree_of_pres _ _ _ _ _ _ PRES13 HP)).
  assert (FP13 : FZP m13 (wz cmz) (wz (Fr + 96)) (wz p2) (wz b2) (wz b0) (D + 3) n3) by (apply (FZP_agree m12 m13 _ _ _ _ _ _ _ FP12); apply AG13; intros x Hx; exact (FZPF_client _ x Hx)).
  assert (SH13 : rw_cells asegs m13 (shad Fr) fz_sh0) by (unfold fz_sh0 in *; tr2 SH12 AG13; exact (sh_client _ _ Hx)).
  assert (CP13 : agree_on CPX m0 m13) by (apply (agree_trans _ m0 m12 m13 CP12); apply AG13; intros x Hx; exact (cpx_client _ x ltac:(intros e He; apply in_cons; exact He) Hx)).
  try clear PRES13; try clear AG13; try clear ART12; try clear MI12; try clear ST12; try clear FP12; try clear SH12; try clear CP12; try clear m12.

  pose proof (fz_wU usp spa Fr gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_SPU p2 h0'' h1'' h2'' v9 j1' j2' j3' j4' j5' j6' j7'
                (wz Fr) (wz p1) (wz p3) (wz ZHC_DATA_HI) (wz (n3 + 2)) (wz (Fr + 32)) (wz SHB) h3'' h4'' h5'' h6'' F13 fc13 m13) as W.
  to_cps RT AF W cf13 Hc13' Σ9 MST. intros cf14 Hc14.
  destruct (ASTA_unpack RT Σ9 _ _ cf14 Hc14) as (ms14 & -> & Hc14'). clear Hc14 Hc13'. unfold e_free_zc in Hc14'.
  apply (zcn_free RT NEEDS Σ9 PMc (wz 0x85080) (wz spa) gp (wz TP_A) h0'' h1'' h2'' (wz usp) (wz spa) (wz p2) j1' j2' j3' j4' j5' j6' j7'
           (wz Fr) (wz p1) (wz p2) (wz p3) (wz ZHC_DATA_HI) (wz (n3 + 2)) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz SHB) h3'' h4'' h5'' h6'' F13 fc13 m13
           p2 n3 lo (PMfd_fdfs_only _ _) MST); try reflexivity; try assumption.
  { rewrite LV9'. left. reflexivity. }
  { exact (COK Σ9 m13 ST13 SP9). }
  { apply (UNW m13 0x85080 ltac:(lia)); [unfold SITE_TRACES, e_fuzz_ret; apply in_or_app; right; cbn; tauto| exact (SAV16 _ _ _ _ _ _ _ _ FP13)]. }
  intros cf15 (Σ10 & v10 & Hc15 & LV10 & FRS10 & SP10 & CR10).
  destruct (ASTA_unpack RT Σ10 _ _ cf15 Hc15) as (ms15 & (m15 & RS15 & (ART15 & MI15 & ST15) & PRES15) & Hc15'). clear Hc15 Hc14'.
  destruct RS15 as (e0 & e1 & e2 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & e3 & e4 & e5 & e6 & F15 & fc15 & ->).
  assert (LV10' : rt_live RT Σ10 = live0).
  { rewrite LV10, LV9'. apply (live_remove_midC p2 n3 []). cbn [app]. intros q k Hin E. subst q.
    pose proof (af_live_disj RT AF Σ9 m13 p2 n3 p2 k [] live0 ART13 ltac:(rewrite LV9'; reflexivity) Hin). pose proof (proj2 (G_live0 p2 k Hin)). clear - H H0 NR. lia. }
  clear LV10. rewrite ESPA in ST15, PRES15. rewrite LV10', FRS9 in PRES15. rewrite FRS9 in FRS10. rewrite SP9 in SP10.
  assert (AG15 : forall P : Z -> Prop, (forall x, P x -> aclient live0 [(Fr, 1%nat)] spa x) -> agree_on P m13 m15) by (intros P HP; exact (agree_of_pres _ _ _ _ _ _ PRES15 HP)).
  assert (FP15 : FZP m15 (wz cmz) (wz (Fr + 96)) (wz p2) (wz b2) (wz b0) (D + 3) n3) by (apply (FZP_agree m13 m15 _ _ _ _ _ _ _ FP13); apply AG15; intros x Hx; exact (FZPF_client _ x Hx)).
  assert (SH15 : rw_cells asegs m15 (shad Fr) fz_sh0) by (unfold fz_sh0 in *; tr2 SH13 AG15; exact (sh_client _ _ Hx)).
  assert (CP15 : agree_on CPX m0 m15) by (apply (agree_trans _ m0 m13 m15 CP13); apply AG15; intros x Hx; exact (cpx_client _ x ltac:(intros e He; exact He) Hx)).
  try clear PRES15; try clear AG15; try clear ART13; try clear MI13; try clear ST13; try clear FP13; try clear SH13; try clear CP13; try clear m13.

  rewrite (ret_pc_even 0x85080) in Hc15' by lia.
  apply (fz_epi_cps Σ10 m15 [] _ _ _ _ _ _ _ (wz 0x85080) e0 e1 e2 v10 l1 l2 l3 l4 l5 l6 l7 (wz p1) (wz p2) (wz p3) (wz ZHC_DATA_HI) (wz (n3 + 2)) (wz (Fr + 32)) (wz SHB) e3 e4 e5 e6 F15 fc15
           ART15 MI15 ST15 LV10' FRS10 SP10 FP15 SH15 CP15 T cf15 Hc15').
  intros cf16 (Σ11 & Hc16 & LV11 & FRS11 & SP11 & CR11). apply Hk. exists Σ11. split; [exact Hc16|]. split; [exact LV11|]. split; [exact FRS11|]. split; [exact SP11|].
  rewrite CR10, CR9, CR8 in CR11. clear - CR11 CR7 CR5. lia.
Qed.

Lemma model_sides : forall out tout rc, c2_pure za cl datz (b0 mod 10) = Some (out, tout, rc) -> Forall (fun c => 0 <= c < 256) out -> zlength out = tout -> tout <= cl ->
  u2_pure za n3 (norm8 out) <> None /\ u2_pure za cl (zhdr_bytes (sel_cm d8) (sel_flags d8) ++ datz) <> None.
Proof using ALLG.
  intros out tout rc EC2 OFB OLEN TOUT. pose proof G_NR as NR. pose proof CLR as CR. pose proof (zo_boundC za the_zapiC_ok n3 ltac:(ul)) as B. fold cl in B.
  split.
  - apply (zo_u2C za the_zapiC_ok); [unfold ZBC_MAX; ul| rewrite norm8_length, OLEN; unfold ZBC_MAX; ul| apply norm8_bytes].
  - apply (zo_u2C za the_zapiC_ok); [unfold ZBC_MAX; ul| | apply Forall_app; split; [exact (proj1 (zhdr_bytes_ok _ _))| exact datz_bytes]].
    unfold zlength in *. rewrite length_app. pose proof datz_len as DLN. unfold zlength in DLN. pose proof (zhdr_bytes_ok (sel_cm d8) (sel_flags d8)) as [_ HL]. unfold zlength in HL. unfold ZBC_MAX. ul.
Qed.

Lemma model_run : forall out tout rc uout ulen rc2,
  c2_pure za cl datz (b0 mod 10) = Some (out, tout, rc) -> u2_pure za n3 out = Some (uout, ulen, rc2) ->
  Forall (fun c => 0 <= c < 256) out -> zlength out = tout -> tout <= cl -> zlength uout <= n3 ->
  harness_exit d8 = (if negb (n3 =? ulen) then Some (ck_msg CK1)
                    else if negb (zlist_eqb datz (norm8 (bufC uout n3))) then Some (ck_msg CK2) else None)
  /\ (zlist_eqb datz (norm8 (bufC uout n3)) = true <-> skipn 3 bs = to_bytes (zstore (zrepeat 0 n3) 0 uout)).
Proof using ALLG.
  intros out tout rc uout ulen rc2 EC2 EU2 OFB OLEN TOUT ULEN. pose proof G_n as GN. pose proof sel_eqs as (ELV & ECM & EFL).
  destruct (model_sides out tout rc EC2 OFB OLEN TOUT) as [_ HD].
  split.
  - unfold harness_exit. change (map bv_unsigned bs) with d8.
    rewrite (harness_exitC_run d8 out tout rc uout ulen rc2); [| rewrite d8_len; exact GN| exact d8_bytes| | | rewrite d8_len; exact HD].
    + rewrite d8_len. reflexivity.
    + rewrite d8_len, ELV. exact EC2.
    + rewrite d8_len, (norm8_id out OFB). exact EU2.
  - rewrite zlist_eqb_eq, <- to_bytes_datz, (bufC_zstore uout n3 ULEN). split.
    + intros E. rewrite E, to_bytes_norm8. reflexivity.
    + intros E. apply to_bytes_injC; [exact datz_bytes| apply norm8_bytes| rewrite to_bytes_norm8; exact E].
Qed.

End FZ.

Section Main.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (OUT_rep : stdout_st -> mem -> Prop) (ERR_rep : mem -> Prop) (IO_FP : list (Z * Z)).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis C2 : rcompress2_cpsA RT.
Hypothesis UNC : runcompress_cpsA RT.
Hypothesis NEEDS : zc_needs RT.
Hypothesis CBD : compressBound_stmtA.
Hypothesis NOCK : NoCkFail.

Local Ltac ul := cbv beta; unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, FUZZ_STACK, ZHC_WRAP_STACK, ZA_STACK, ZC_MIN, ZC_MAX, ZHC_DATA_A, ZHC_DATALEN_A in *; lia.

Local Ltac trA H AGF := apply (rw_cells_agree_nw asegs _ _ _ _ H); apply AGF; intros y Hy; cbn [cells_size csize Nat.add] in Hy.
Local Ltac trB H AG := apply (rw_cells_agree_nw asegs _ _ _ _ H); eapply agree_sub; [exact AG|]; intros y Hy; cbn [cells_size csize Nat.add] in Hy; cbv beta.

Lemma fz_core : forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (d : Z) (bs : list byte) (lo : Z) (T : TSet) (c : config),
  a0 = wz d -> a1 = wz (Z.of_nat (length bs)) -> tp = wz TP_A -> ra = wz e_fuzz_ret ->
  0 < d -> Z.of_nat (length bs) < 2^26 -> bytes_at asegs m d bs ->
  ((exists p k, In (p, k) (rt_live RT Σ) /\ p <= d /\ d + Z.of_nat (length bs) <= p + k) \/ bs = []) ->
  rt_frames RT Σ = [] -> (forall p k, In (p, k) (rt_live RT Σ) -> 0 < k) ->
  Z.of_nat (length (rt_live RT Σ)) + FUZZ_LIVE <= LIVE_MAX -> FUZZ_COST <= rt_credit RT Σ ->
  (bv_unsigned s0 < bv_unsigned sp \/ bv_unsigned s0 mod 8 <> 0 \/ 2^63 <= bv_unsigned s0) ->
  LIB_A m -> ERR_rep m -> io_ssp m -> ART RT Σ m -> mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> rt_sp0 RT Σ - STACK_WIN <= lo -> lo + FUZZ_STACK <= bv_unsigned sp ->
  bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp <= rt_sp0 RT Σ ->
  ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fuzz m)) c ->
  ((Z.of_nat (length bs) < ZC_MIN \/ ZC_MAX < Z.of_nat (length bs)) ->
     forall c', EPIQ RT IO_FP F0 fs0 gp (bv_unsigned sp) lo (rt_sp0 RT Σ) (rt_live RT Σ) m s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra [] (rt_credit RT Σ - 1) c' ->
     rz asegs c' T) ->
  (ZC_MIN <= Z.of_nat (length bs) <= ZC_MAX ->
     forall c' (spa Fr : Z), bv_unsigned sp + -208 <= spa <= bv_unsigned sp + -192 -> spa mod 32 = 0 -> Fr mod 64 = 0 -> SEGTOP_A <= Fr ->
       (Fr + 128 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr) -> Fr + 128 <= lo ->
       (forall q k, In (q, k) (rt_live RT Σ) -> apart lo Fr q k /\ 0 < k) ->
       (exists p k, In (p, k) (rt_live RT Σ) /\ p <= d /\ d + Z.of_nat (length bs) <= p + k) ->
       FRONTQ RT IO_FP F0 fs0 gp (bv_unsigned sp) spa lo Fr (rt_sp0 RT Σ) d (Z.of_nat (length bs)) bs (rt_live RT Σ) m s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra (rt_credit RT Σ) c' ->
       rz asegs c' T) ->
  rz asegs c T.
Proof using AF ERR_loc OUT_loc IO_img C2 UNC NEEDS CBD.
  intros Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m d bs lo T c
    -> -> -> ERA D0 NB BD INL FRS LPOS LMAX CRED S0C LIB0 ERR0 SSP0 ART0 MI0 ST0 LOW LOR SPT SPA SP0 Hc KOOR KINR. subst ra.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  set (usp := bv_unsigned sp) in *. set (n := Z.of_nat (length bs)) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP in Hc.
  pose proof (MST := PMfd_mat_stable F0 fs0).
  assert (G_c0 : fp_stop usp (bv_unsigned s0)) by (unfold fp_stop; clear - S0C; lia).
  assert (LR0 : forall p k, In (p, k) (rt_live RT Σ) -> 0 < p /\ p + k <= lo /\ (p + k <= 0x10000 \/ SEGTOP_A <= p)).
  { intros p k Hin. destruct (af_live_range RT AF Σ m p k ART0 Hin) as (R0 & R1 & R2). split; [exact R0|]. split; [lia| exact R2]. }

  assert (MID : forall (spa : Z) (m1 : mem) (a1' a2' : word) (cs0 cs2 : list cell) (j24 j32 j40 j48 j56 j64 j80 : list byte),
            usp + -208 <= spa <= usp + -192 -> spa mod 32 = 0 -> agree_on (fun y => y < spa \/ usp <= y) m m1 -> wmono asegs m m1 ->
            mem_inv asegs m1 -> stk asegs m1 lo spa ->
            rw_cells asegs m1 spa cs0 -> Z.of_nat (cells_size cs0) = 24 ->
            rw_cells asegs m1 (spa + 24) [CB 8 j24; CB 8 j32; CB 8 j40; CB 8 j48; CB 8 j56] -> rw_cells asegs m1 (spa + 64) [CB 16 j64] -> rw_cells asegs m1 (spa + 80) [CB 8 j80] ->
            rw_cells asegs m1 (spa + 88) cs2 -> Z.of_nat (cells_size cs2) = usp + -104 - (spa + 88) ->
            rw_cells asegs m1 (usp + -104) (fz_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 (wz e_fuzz_ret)) ->
            forall cf, ASTA RT Σ (PMfd F0 fs0) (eq (entry_st (wz 0x84d6c) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz 128) a1' a2' a3 a4 a5 a6 a7
                                                 s2 (wz n) (wz d) s5 s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6 F fc (e_stack_malloc 1) m1)) cf ->
            rz asegs cf T).
  { intros spa m1 a1' a2' cs0 cs2 j24 j32 j40 j48 j56 j64 j80 SPA1 SPA2 AG1 WM1 MI1 ST1 S0 Z0 SL S64 S80 S2 Z2 SAV cf Hcf.
    assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; ul).
    assert (ART1 : ART RT Σ m1).
    { apply (af_frame RT AF Σ m m1 spa ART0 ltac:(ul)); [| exact WM1].
      intros a Ha. apply AG1. destruct (Z_lt_le_dec (bv_unsigned a) spa) as [H|H]; [left; exact H|].
      destruct (Z_lt_le_dec (bv_unsigned a) usp) as [H'|H']; [exfalso; apply Ha; left; ul| right; exact H']. }
    eapply (cps_realizes asegs _ _ _ cf).
    { eapply (zcn_smalloc1 RT NEEDS Σ (PMfd F0 fs0) (wz 0x84d6c) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz 128) a1' a2' a3 a4 a5 a6 a7
                s2 (wz n) (wz d) s5 s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6 F fc m1 lo (PMfd_fdfs_only _ _) MST); try reflexivity.
      - right; right; reflexivity.
      - rewrite FRS. cbn. unfold FRAMES_MAX. lia.
      - unfold FUZZ_COST in CRED. clear - CRED. assert (1 <= 2 ^ 31) by (cbn; lia). lia.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EUS. split; [exact ST1|]. split; [exact LOW|]. split; [ul|]. split; [ul|]. clear - SPA2. Z.div_mod_to_equations. lia. }
    { exact Hcf. }
    intros cf2 (Σ1 & Fr & Hc2 & FRS1 & LV1 & SP1 & CR1 & F0' & FR64 & FUT).
    destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PR2 & WF2 & WS2) & Hc2'). clear Hc2.
    destruct RS2 as (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F2 & fc2 & ->).
    rewrite EUS in ST2, PR2. rewrite FRS in FRS1, PR2.
    change (fs_size 1) with 128 in WF2, WS2, FUT. change (128 - 8) with 120 in WF2. change (128 / 8) with 16 in WS2.
    assert (INF : In (Fr, 1%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
    pose proof (af_frames_range RT AF Σ1 m2 Fr 1 ART2 INF) as (_ & FR1' & _ & FRA). change (fs_size 1) with 128 in FR1', FRA. rewrite SP1 in FR1'.
    pose proof (af_frames_align RT AF Σ1 m2 Fr 1 ART2 INF) as (_ & FSEG).
    pose proof (af_frames_hi RT AF Σ1 m2 Fr 1 ART2 INF) as FPL. change (fs_size 1) with 128 in FPL.
    pose proof (af_fshadow_apart RT AF Σ1 m2 Fr 1 ART2 INF) as (FSA & _). change (fs_size 1) with 128 in FSA.
    rewrite (shad_add Fr 128) in FSA by (clear - FR64; Z.div_mod_to_equations; lia). change (128 / 8) with 16 in FSA.
    assert (LIVE0 : forall q k, In (q, k) (rt_live RT Σ) -> apart lo Fr q k /\ 0 < k).
    { intros q k Hin. destruct (LR0 q k Hin) as (R0 & R1 & R2). pose proof (LPOS q k Hin). rewrite <- LV1 in Hin.
      split; [| lia]. split; [exact R0|]. split; [exact R1|]. split; [exact R2|]. split; [exact (FRA q k Hin)| exact (FSA q k Hin)]. }
    assert (GFLO : Fr + 128 <= lo) by lia.

    assert (AGC2 : forall (P : Z -> Prop), (forall y, P y -> aclient (rt_live RT Σ) [] spa y) -> agree_on P m1 m2) by (intros P H; exact (agree_of_pres _ _ _ _ _ _ PR2 H)).
    assert (S0' : rw_cells asegs m2 spa cs0) by (apply (rw_cells_agree_nw asegs _ _ _ _ S0); apply AGC2; intros y Hy; left; ul).
    assert (SL' : rw_cells asegs m2 (spa + 24) [CB 8 j24; CB 8 j32; CB 8 j40; CB 8 j48; CB 8 j56]) by (trA SL AGC2; left; ul).
    assert (S64' : rw_cells asegs m2 (spa + 64) [CB 16 j64]) by (trA S64 AGC2; left; ul).
    assert (S80' : rw_cells asegs m2 (spa + 80) [CB 8 j80]) by (trA S80 AGC2; left; ul).
    assert (S2' : rw_cells asegs m2 (spa + 88) cs2) by (apply (rw_cells_agree_nw asegs _ _ _ _ S2); apply AGC2; intros y Hy; left; ul).
    assert (SAV' : rw_cells asegs m2 (usp + -104) (fz_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 (wz e_fuzz_ret))) by (unfold fz_saved in *; trA SAV AGC2; left; ul).
    destruct (wr_at_rw_CB m2 Fr 120 WF2 ltac:(lia)) as (jf & JF).
    apply (rw_cells_split_CB asegs _ _ [] 120 _ [] [24; 8; 8; 24; 8; 24; 8; 16]%nat) in JF; [| reflexivity]. cbn [mk_CB_cells app] in JF.
    apply (rw_cells_app m2 Fr [CB 24 (firstn 24 jf)] _) in JF as [HDRJ JF]. cbn [cells_size csize Nat.add] in JF.
    apply (rw_cells_app m2 _ [CB 8 (firstn 8 (skipn 24 jf))] _) in JF as [_ JF]. cbn [cells_size csize Nat.add] in JF.
    apply (rw_cells_app m2 _ [CB 8 (firstn 8 (skipn 8 (skipn 24 jf)))] _) in JF as [F32 JF]. cbn [cells_size csize Nat.add] in JF.
    apply (rw_cells_app m2 _ [CB 24 (firstn 24 (skipn 8 (skipn 8 (skipn 24 jf))))] _) in JF as [_ JF]. cbn [cells_size csize Nat.add] in JF.
    apply (rw_cells_app m2 _ [CB 8 (firstn 8 (skipn 24 (skipn 8 (skipn 8 (skipn 24 jf)))))] _) in JF as [F64 JF]. cbn [cells_size csize Nat.add] in JF.
    apply (rw_cells_app m2 _ [CB 24 (firstn 24 (skipn 8 (skipn 24 (skipn 8 (skipn 8 (skipn 24 jf))))))] _) in JF as [_ JF]. cbn [cells_size csize Nat.add] in JF.
    apply (rw_cells_app m2 _ [CB 8 (firstn 8 (skipn 24 (skipn 8 (skipn 24 (skipn 8 (skipn 8 (skipn 24 jf)))))))] _) in JF as [F96 _].
    replace (Fr + Z.of_nat 24 + Z.of_nat 8) with (Fr + 32) in F32 by lia.
    replace (Fr + Z.of_nat 24 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 24) with (Fr + 64) in F64 by lia.
    replace (Fr + Z.of_nat 24 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 24 + Z.of_nat 8 + Z.of_nat 24) with (Fr + 96) in F96 by lia.
    destruct (wr_at_rw_CB m2 (shad Fr) 16 WS2 ltac:(lia)) as (js & JS).

    pose proof (fz_wB usp spa Fr d n (firstn 24 jf) js j80 gp (wz TP_A) w0 w1 w2 e1 e2 e3 e4 e5 e6 e7 s2 s5 s6 s7 s9 s10 s8 w3 w4 w5 w6 F2 fc2 m2
                  ltac:(unfold SEGTOP_A in FSEG; lia) FR64 FPL ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) HDRJ JS S80' MI2) as W.
    unfold entry_st in Hc2'. to_cps RT AF W cf2 Hc2' Σ1 MST. intros cf3 Hc3.
    destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (m3 & -> & MU3 & WM3 & MI3 & HDR3 & SH3 & S80_3) & Hc3'). clear Hc3 Hc2'.
    assert (AG3 : agree_on (fun x => ~ (Fr <= x < Fr + 24) /\ ~ (shad Fr <= x < shad Fr + 16) /\ ~ (spa + 80 <= x < spa + 88)) m2 m3).
    { apply (agree_of_munch _ _ _ _ MU3). intros x (X1 & X2 & X3). cbn [outside]. split; [exact X1|]. split; [exact X2|]. split; [exact X3| exact I]. }
    assert (SHLO' : shad Fr + 16 <= lo) by (unfold shad, SHB; unfold SEGTOP_A in FSEG; clear - FR1' LOW SP0W FSEG; unfold STACK_WIN in *; Z.div_mod_to_equations; lia).
    assert (SEPH' : Fr + 128 <= shad Fr \/ shad Fr + 16 <= Fr) by (unfold shad, SHB; unfold SEGTOP_A in FSEG; clear - FSEG FPL FR64; Z.div_mod_to_equations; lia).
    assert (ART3 : ART RT Σ1 m3).
    { apply (af_frame RT AF Σ1 m2 m3 spa ART2); [rewrite SP1; ul| | exact WM3]. intros a Ha. apply AG3. rewrite FRS1 in Ha.
      split; [intros Hin; apply Ha; right; right; right; left; exists Fr, 1%nat; split; [left; reflexivity| change (fs_size 1) with 128; lia]|].
      split; [intros Hin; apply Ha; right; right; right; right; exists Fr, 1%nat; split; [left; reflexivity| change (fs_size 1) with 128; rewrite (shad_add Fr 128) by (clear - FR64; Z.div_mod_to_equations; lia); change (128 / 8) with 16; exact Hin]|].
      intros Hin; apply Ha; left; ul. }
    assert (ST3 : stk asegs m3 lo spa) by (apply (stk_agree_nw asegs m2 m3 _ _ ST2); eapply agree_sub; [exact AG3|]; intros y Hy; cbv beta; clear - Hy SHLO' GFLO LOR SPA1; ul).

    assert (SL3 : rw_cells asegs m3 (spa + 24) [CB 8 j24; CB 8 j32; CB 8 j40; CB 8 j48; CB 8 j56]) by (trB SL' AG3; clear - Hy SHLO' GFLO LOR SPA1; ul).
    pose proof (proj1 (rw_cells_app m3 _ [CB 8 j24] _) SL3) as [X24 R]. destruct (rw_CB8_word m3 _ _ X24) as (v24 & _ & V24). cbn [cells_size csize Nat.add] in R.
    pose proof (proj1 (rw_cells_app m3 _ [CB 8 j32] _) R) as [X32 R2]. destruct (rw_CB8_word m3 _ _ X32) as (v32 & _ & V32). cbn [cells_size csize Nat.add] in R2. clear R.
    pose proof (proj1 (rw_cells_app m3 _ [CB 8 j40] _) R2) as [X40 R3]. destruct (rw_CB8_word m3 _ _ X40) as (v40 & _ & V40). cbn [cells_size csize Nat.add] in R3. clear R2.
    pose proof (proj1 (rw_cells_app m3 _ [CB 8 j48] _) R3) as [X48 X56]. destruct (rw_CB8_word m3 _ _ X48) as (v48 & _ & V48). cbn [cells_size csize Nat.add] in X56. clear R3.
    destruct (rw_CB8_word m3 _ _ X56) as (v56 & _ & V56).
    assert (SLW : rw_cells asegs m3 (spa + 24) [C8 (wz v24); C8 (wz v32); C8 (wz v40); C8 (wz v48); C8 (wz v56)]).
    { apply (proj2 (rw_cells_app m3 _ [C8 (wz v24)] _)). split; [exact V24|]. cbn [cells_size csize Nat.add].
      apply (proj2 (rw_cells_app m3 _ [C8 (wz v32)] _)). split; [exact V32|]. cbn [cells_size csize Nat.add].
      apply (proj2 (rw_cells_app m3 _ [C8 (wz v40)] _)). split; [exact V40|]. cbn [cells_size csize Nat.add].
      apply (proj2 (rw_cells_app m3 _ [C8 (wz v48)] _)). split; [exact V48|]. cbn [cells_size csize Nat.add]. exact V56. }
    clear X24 X32 X40 X48 X56 V24 V32 V40 V48 V56 SL3.
    destruct (zhc_cell_rw ZHC_DATA_A m3 seg_rw_dataC) as (vd & VD). destruct (zhc_cell_rw ZHC_DATALEN_A m3 seg_rw_datalenC) as (vn & VN).
    assert (FP3 : FZP usp spa Fr s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 (wz e_fuzz_ret) m3 (wz v24) (wz v32) (wz v40) (wz v48) (wz v56) (bv_unsigned vd) (bv_unsigned vn)).
    { split; [| split; [do 3 eexists; exact HDR3| unfold zhc_statics; rewrite !Z_to_bv_bv_unsigned; exact (conj VD VN)]].
      split; [exists cs0; split; [trB S0' AG3; clear - Hy SHLO' GFLO LOR SPA1 Z0; ul| exact Z0]|]. split; [exact SLW|].
      split; [exists [CB 16 j64]; split; [trB S64' AG3; clear - Hy SHLO' GFLO LOR SPA1; ul| reflexivity]|]. split; [exact S80_3|].
      split; [exists cs2; split; [trB S2' AG3; clear - Hy SHLO' GFLO LOR SPA1 Z2; ul| exact Z2]|]. unfold fz_saved in *. trB SAV' AG3; clear - Hy SHLO' GFLO LOR SPA1; ul. }
    assert (CP3 : agree_on (CPX IO_FP usp (rt_live RT Σ)) m m3).
    { apply (agree_trans _ m m2 m3).
      - apply (agree_trans _ m m1 m2).
        + eapply agree_sub; [exact AG1|]. intros y [[Ha _]|(Hs & _)].
          * destruct Ha as [H|[H|[(p & k & Hin & H)|[(f & k & [] & _)|(f & k & [] & _)]]]]; [right; lia| pose proof (client_static_range y H); left; ul| destruct (LR0 p k Hin) as (_ & R1 & _); left; ul].
          * pose proof (client_static_range y Hs). left. ul.
        + apply AGC2. intros y [[Ha _]|(Hs & _)]; [| right; left; exact Hs]. apply (aclient_mono _ _ _ _ _ _ _ Ha); [auto| intros e []| lia].
      - eapply agree_sub; [exact AG3|]. intros y Hy. cbv beta.
        assert (NS : ~ (spa + 80 <= y < spa + 88)).
        { destruct Hy as [[Ha _]|(Hs & _)]; [| pose proof (client_static_range y Hs); ul].
          destruct Ha as [H|[H|[(p & k & Hin & H)|[(f & k & [] & _)|(f & k & [] & _)]]]]; [ul| pose proof (client_static_range y H); ul| destruct (LR0 p k Hin) as (_ & R1 & _); ul]. }
        split; [| split; [| exact NS]].
        + destruct Hy as [[Ha _]|(Hs & _)]; [| pose proof (client_static_range y Hs); clear - H FSEG; lia].
          destruct Ha as [H|[H|[(p & k & Hin & H)|[(f & k & [] & _)|(f & k & [] & _)]]]]; [clear - H GFLO LOR; ul| pose proof (client_static_range y H); clear - H0 FSEG; lia|].
          rewrite <- LV1 in Hin. pose proof (FRA p k Hin). clear - H H0. lia.
        + destruct Hy as [[Ha _]|(Hs & _)]; [| pose proof (client_static_range y Hs); unfold shad, SHB; clear - H FSEG; unfold SEGTOP_A in *; Z.div_mod_to_equations; lia].
          destruct Ha as [H|[H|[(p & k & Hin & H)|[(f & k & [] & _)|(f & k & [] & _)]]]]; [clear - H SHLO' LOR; ul| pose proof (client_static_range y H); unfold shad, SHB; clear - H0 FSEG; unfold SEGTOP_A in *; Z.div_mod_to_equations; lia|].
          rewrite <- LV1 in Hin. pose proof (FSA p k Hin). clear - H H0. lia. }
    clear MU3 WM3 AGC2 PR2 WM2 ART2 MI2 ST2 S0' SL' S64' S80' S2' SAV' HDRJ JS F0'.

    pose proof (fz_wBr usp spa Fr gp (wz TP_A) ltac:(unfold SEGTOP_A in FSEG; lia) FR64 FPL ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) n w0 w1 w2 (wz 0x84cf8) (wz (-14)) (wz (-8)) (wz (-15)) e6 e7 (wz n) (wz d) s5 s6 s7 s8 (wz SHB) w3 w4 w5 w6 F2 fc2 m3 ltac:(ul)) as W.
    to_cps RT AF W cf3 Hc3' Σ1 MST. intros cf4 Hc4.
    destruct (ASTA_unpack RT Σ1 _ _ cf4 Hc4) as (ms4 & CASE & Hc4'). clear Hc4 Hc3'.
    destruct CASE as [(OOR & ->)|(INR & ->)].
    -
      apply (fz_epi_cps RT AF IO_FP F0 fs0 gp usp spa lo Fr (rt_sp0 RT Σ) bs (rt_live RT Σ) m s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 (wz e_fuzz_ret)
               LOW LOR SPT (conj SP0W (proj2 SP0R)) SPA1 FR64 FSEG FPL GFLO LIVE0
               Σ1 m3 [] (wz v24) (wz v32) (wz v40) (wz v48) (wz v56) (bv_unsigned vd) (bv_unsigned vn) (wz 0x84d6c) w0 w1 w2 (wz (n + - (ZC_MAX + 1))) (wz (9 - ZC_MAX)) (wz 0x84cf8) (wz (-14)) (wz (-8)) (wz (-15)) e6 e7
               (wz n) (wz d) s5 s6 s7 s8 (wz SHB) w3 w4 w5 w6 F2 fc2 ART3 MI3 ST3 ltac:(rewrite LV1; reflexivity) FRS1 SP1 FP3 SH3 CP3 T cf4 Hc4').
      intros cf5 (Σ' & Hc5 & LV' & FRS' & SP' & CR'). apply (KOOR OOR cf5). exists Σ'. split; [exact Hc5|]. split; [exact LV'|]. split; [exact FRS'|]. split; [exact SP'| rewrite CR1 in CR'; exact CR'].
    -
      assert (PAY : exists p k, In (p, k) (rt_live RT Σ) /\ p <= d /\ d + n <= p + k).
      { destruct INL as [X| E]; [exact X|]. exfalso. subst bs. cbn in n. subst n. unfold ZC_MIN in INR. lia. }
      assert (AGL : agree_on (fun x => Fr + 24 <= x < Fr + 120) m2 m3).
      { eapply agree_sub; [exact AG3|]. intros y Hy. cbv beta in *. clear - Hy SEPH' GFLO LOR SPA1. ul. }
      assert (F32_3 : rw_cells asegs m3 (Fr + 32) [CB 8 (firstn 8 (skipn 8 (skipn 24 jf)))]) by (trB F32 AGL; clear - Hy; lia).
      assert (F64_3 : rw_cells asegs m3 (Fr + 64) [CB 8 (firstn 8 (skipn 24 (skipn 8 (skipn 8 (skipn 24 jf)))))]) by (trB F64 AGL; clear - Hy; lia).
      assert (F96_3 : rw_cells asegs m3 (Fr + 96) [CB 8 (firstn 8 (skipn 24 (skipn 8 (skipn 24 (skipn 8 (skipn 8 (skipn 24 jf)))))))]) by (trB F96 AGL; clear - Hy; lia).
      apply (fz_front_cps RT AF OUT_rep ERR_rep IO_FP ERR_loc OUT_loc IO_img C2 UNC NEEDS CBD F0 fs0 gp usp spa lo Fr (rt_sp0 RT Σ) d n bs (rt_live RT Σ) m
               s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 (wz e_fuzz_ret)
               LOW LOR SPT SP0 (conj SP0W (proj2 SP0R)) SPA SPA1 SPA2 FR64 FSEG FPL GFLO INR eq_refl D0 G_c0 eq_refl BD LIB0 ERR0 SSP0 LIVE0 PAY (rt_credit RT Σ) CRED
               Σ1 m3 (wz v24) (wz v32) (wz v40) (wz v48) (wz v56) (bv_unsigned vd) (bv_unsigned vn) _ _ _ w0 w1 w2 e6 e7 s5 s6 s7 s8 w3 w4 w5 w6 F2 fc2
               ART3 MI3 ST3 ltac:(rewrite LV1; reflexivity) FRS1 SP1 ltac:(rewrite CR1; lia) LMAX FP3 SH3 CP3 F32_3 F64_3 F96_3 T cf4 Hc4').
      intros cf5 FQ. exact (KINR INR cf5 spa Fr SPA1 SPA2 FR64 FSEG FPL GFLO LIVE0 PAY FQ). }

  assert (A32 : usp mod 32 = 0 \/ usp mod 32 = 16) by (clear - SPA; Z.div_mod_to_equations; lia).
  assert (CC : client_consts m) by exact (af_client_consts RT AF Σ m ART0).
  unfold entry_st in Hc.
  destruct A32 as [A32|A32].
  - pose proof (fz_wA0 usp lo d n (wz e_fuzz_ret) gp (wz TP_A) t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                  ST0 ltac:(ul) ltac:(ul) ltac:(ul) A32 CC MI0) as W.
    unfold entry_st, e_fuzz in W. to_cps RT AF W c Hc Σ MST. intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & a1' & a2' & jw & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1'). clear Hc1.
    apply (rw_cells_split_CB asegs _ _ [C8 (wz 0)] 80 _ (fz_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 (wz e_fuzz_ret)) [16; 8; 8; 8; 8; 8; 16; 8]%nat) in FR1; [| reflexivity].
    cbn [mk_CB_cells app] in FR1.
    lazymatch type of FR1 with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?rest) =>
      apply (rw_cells_app m1 _ [c0; c1] (c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: rest)) in FR1 as [X0 FR1];
      apply (rw_cells_app m1 _ [c2; c3; c4; c5; c6] (c7 :: c8 :: rest)) in FR1 as [XS FR1];
      apply (rw_cells_app m1 _ [c7] (c8 :: rest)) in FR1 as [X64 FR1];
      apply (rw_cells_app m1 _ [c8] rest) in FR1 as [X80 XSAV] end.
    cbn [cells_size csize Nat.add] in XS, X64, X80, XSAV.
    replace (usp + -192 + Z.of_nat 24) with (usp + -192 + 24) in XS by lia.
    replace (usp + -192 + Z.of_nat 24 + Z.of_nat 40) with (usp + -192 + 64) in X64 by lia.
    replace (usp + -192 + Z.of_nat 24 + Z.of_nat 40 + Z.of_nat 16) with (usp + -192 + 80) in X80 by lia.
    replace (usp + -192 + Z.of_nat 24 + Z.of_nat 40 + Z.of_nat 16 + Z.of_nat 8) with (usp + -104) in XSAV by lia.
    unfold entry_st in Hc1'.
    assert (XNIL : rw_cells asegs m1 (usp + -192 + 88) []) by (replace (usp + -192 + 88) with (usp + -104) by lia; exact (proj1 (proj1 (rw_cells_app m1 (usp + -104) [] _) XSAV))).
    apply (MID (usp + -192) m1 a1' a2' _ [] _ _ _ _ _ _ _ ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia)
             ltac:(apply (agree_of_munch _ _ _ _ MU1); intros y Hy; cbn [outside]; split; [lia| exact I]) WM1 MI1 ST1 X0 eq_refl XS X64 X80 XNIL); [cbn; lia| exact XSAV| exact Hc1'].
  - pose proof (fz_wA16 usp lo d n (wz e_fuzz_ret) gp (wz TP_A) t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                  ST0 ltac:(ul) ltac:(ul) ltac:(ul) A32 CC MI0) as W.
    unfold entry_st, e_fuzz in W. to_cps RT AF W c Hc Σ MST. intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & a1' & a2' & jg & jw & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1'). clear Hc1.
    apply (rw_cells_split_CB asegs _ _ [CB 16 jg; C8 (wz 0)] 80 _ (fz_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 (wz e_fuzz_ret)) [8; 8; 8; 8; 8; 16; 8; 16]%nat) in FR1; [| reflexivity].
    cbn [mk_CB_cells app] in FR1.
    lazymatch type of FR1 with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?rest) =>
      apply (rw_cells_app m1 _ [c0; c1] (c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: rest)) in FR1 as [X0 FR1];
      apply (rw_cells_app m1 _ [c2; c3; c4; c5; c6] (c7 :: c8 :: c9 :: rest)) in FR1 as [XS FR1];
      apply (rw_cells_app m1 _ [c7] (c8 :: c9 :: rest)) in FR1 as [X64 FR1];
      apply (rw_cells_app m1 _ [c8] (c9 :: rest)) in FR1 as [X80 FR1];
      apply (rw_cells_app m1 _ [c9] rest) in FR1 as [X88 XSAV] end.
    cbn [cells_size csize Nat.add] in XS, X64, X80, X88, XSAV.
    replace (usp + -208 + Z.of_nat 24) with (usp + -208 + 24) in XS by lia.
    replace (usp + -208 + Z.of_nat 24 + Z.of_nat 40) with (usp + -208 + 64) in X64 by lia.
    replace (usp + -208 + Z.of_nat 24 + Z.of_nat 40 + Z.of_nat 16) with (usp + -208 + 80) in X80 by lia.
    replace (usp + -208 + Z.of_nat 24 + Z.of_nat 40 + Z.of_nat 16 + Z.of_nat 8) with (usp + -208 + 88) in X88 by lia.
    replace (usp + -208 + Z.of_nat 24 + Z.of_nat 40 + Z.of_nat 16 + Z.of_nat 8 + Z.of_nat 16) with (usp + -104) in XSAV by lia.
    unfold entry_st in Hc1'.
    apply (MID (usp + -208) m1 a1' a2' _ _ _ _ _ _ _ _ _ ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia)
             ltac:(apply (agree_of_munch _ _ _ _ MU1); intros y Hy; cbn [outside]; split; [lia| exact I]) WM1 MI1 ST1 X0 eq_refl XS X64 X80 X88); [cbn; lia| exact XSAV| exact Hc1'].
Qed.

Local Ltac gather :=
  lazymatch goal with |- _ => idtac end.

Theorem fuzz_one_ret_proofA : fuzz_one_ret RT OUT_rep ERR_rep IO_FP LIB_A.
Proof using AF ERR_loc OUT_loc IO_img C2 UNC NEEDS CBD.
  intros Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m d bs lo
    HXN FD2 A0 A1 TP RA D0 NB BD INL FRS LPOS LMAX CRED S0C LIB0 ERR0 SSP0 ART0 MI0 ST0 LOW LOR SPT SPA SP0 T c Hc Hk.
  unfold harness_msg. change (evw 2 []) with (@nil event).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof (MST := PMfd_mat_stable F0 fs0).
  assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (G_c0 : fp_stop (bv_unsigned sp) (bv_unsigned s0)) by (unfold fp_stop; clear - S0C; lia).
  assert (NLIBm : forall x, outside LIB_FP x -> ~ (ZHC_DATA_A <= x < ZHC_DATA_A + 8) /\ ~ (ZHC_DATALEN_A <= x < ZHC_DATALEN_A + 8)).
  { intros x OL. pose proof (not_in_ranges_of_outside _ _ OL) as NL. unfold ZHC_DATA_A, ZHC_DATALEN_A.
    split; intros Hin; apply NL; [exists 0x5f6f80, 0x5f6f88| exists 0x5f6fa0, 0x5f6fa8]; (split; [unfold LIB_FP; first [do 5 right; left; reflexivity| do 6 right; left; reflexivity]| lia]). }

  assert (FIN : forall c' (Σ' : rts RT) cred, rt_credit RT Σ - FUZZ_COST <= cred ->
            EPIQ RT IO_FP F0 fs0 gp (bv_unsigned sp) lo (rt_sp0 RT Σ) (rt_live RT Σ) m s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra [] cred c' -> rz asegs c' T).
  { intros c' Σx cred HCR (Σ' & Hc' & LV' & FRS' & SP' & CR'). apply Hk. exists Σ', []. split.
    - apply (ASTA_conseq RT Σ' _ _ _ c' Hc'). intros ms (m' & RS & AFT & CPA). exists m'. rewrite <- ESP, <- TP in RS. split; [exact RS|]. split; [exact AFT|].
      assert (STA : forall a : word, in_ranges IO_FP (bv_unsigned a) -> m' a = m a).
      { intros a Ha. apply CPA. right. destruct (IO_img _ Ha) as (X1 & _ & X3). split; [exact X1| exact (NLIBm _ X3)]. }
      split; [intros a Ha Ho; apply CPA; left; split; [rewrite FRS in Ha; exact Ha| exact Ho]|].
      split; [apply (LIB_A_statC m m' LIB0); eapply agree_sub; [exact CPA|]; intros x Hx; right; exact Hx|].
      split; [exact (ERR_loc m m' ERR0 STA)|]. intros so HO. exact (OUT_loc so m m' HO STA).
    - split; [exact LV'|]. split; [split; [unfold FUZZ_LEAK; cbn; lia| intros p k []]|]. split; [exact FRS'|]. split; [exact SP'| clear - CR' HCR; lia]. }
  assert (R : rz asegs c T).
  2:{ eapply rz_conseq'; [exact R|]. apply t_eq_sym, t_emit_nil_eq. eapply rz_nonempty. exact R. }
  apply (fz_core Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m d bs lo T c
           A0 A1 TP RA D0 NB BD INL FRS LPOS LMAX CRED S0C LIB0 ERR0 SSP0 ART0 MI0 ST0 LOW LOR SPT SPA SP0 Hc).
  { intros OOR c' EQ. apply (FIN c' Σ (rt_credit RT Σ - 1)); [clear; unfold FUZZ_COST; change (2 ^ 34) with 17179869184; lia| exact EQ]. }
  intros INR c' spa Fr SPA1 SPA2 FR64 FSEG FPL GFLO LIVE0 PAY FQ.
  destruct FQ as [FQ|FQ].
  { (* the fixed asan build, case M of FRONTQ: compress2 returned Z_MEM_ERROR by the binary's word test, so the binary
       goes to the free path at fz_wL's start (fz_back_cps): no uncompress, no compare, no exit message. *)
    destruct FQ as (Σ4 & m4 & p1 & p2 & out & tout & rc & j32 & Hc4 & ART4 & MI4 & ST4 & LV4 & FRS4 & SP4 & CR4 & FP4 & SH4 & CP4 & F32 & F64 & F96
                    & AP1 & AP2 & DJ12 & P1A & P2A & BO & EC2 & OFB & OLEN & TOUT).
    destruct (ASTA_unpack RT Σ4 _ _ c' Hc4) as (ms4 & (x1 & g0 & g1 & g2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & g3 & g4 & g5 & g6 & s7v & s8v & F4 & fc4 & ->) & Hc4'). clear Hc4.
    set (usp := bv_unsigned sp) in *.
    apply (fz_back_cps RT AF OUT_rep ERR_rep IO_FP ERR_loc OUT_loc IO_img C2 UNC NEEDS CBD F0 fs0 gp usp spa lo Fr (rt_sp0 RT Σ) d (Z.of_nat (length bs)) bs (rt_live RT Σ) m
             s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra LOW LOR SPT SP0 (conj SP0W (proj2 SP0R)) SPA SPA1 SPA2 FR64 FSEG FPL GFLO INR eq_refl D0 G_c0 RA BD LIB0 ERR0 SSP0 LIVE0 PAY (rt_credit RT Σ) CRED
             Σ4 m4 p1 p2 out j32 tout (n3 (Z.of_nat (length bs))) x1 g0 g1 g2 k0 k1 k2 k3 k4 k5 k6 k7 g3 g4 g5 g6 s7v s8v F4 fc4
             ltac:(split; [exact ART4| split; [exact MI4| split; [exact ST4| split; [exact LV4| split; [exact FRS4| split; [exact SP4| split; [exact FP4| split; [exact SH4| split; [exact CP4| split; [exact AP1| split; [exact AP2| split; [exact DJ12| split; [exact P1A| exact P2A]]]]]]]]]]]]])
             F32 F64 F96 BO OFB OLEN TOUT CR4 LMAX T c' Hc4').
    intros c8 EQ. refine (FIN c8 Σ4 _ _ EQ).
    clear - CR4 INR. unfold cl, n3 in *. rewrite (zc_bound_eqn (Z.of_nat (length bs) + -3)) in * by ul.
    unfold FUZZ_COST, mcost, ZHC_C2_COST, ZHC_U2_COST, ZCA_BLK_COST, ZA_DEFL_COSTC, ZA_INFL_COSTC, ZA_END_COST in *. change (2 ^ 34) with 17179869184.
    repeat match goal with |- context [if ?c then _ else _] => destruct c | H : context [if ?c then _ else _] |- _ => destruct c end; ul. }
  destruct FQ as (Σ4 & m4 & p1 & p2 & out & uout & tout & rc & ulen & rc2 & j32 & Hc4 & ART4 & MI4 & ST4 & LV4 & FRS4 & SP4 & CR4 & FP4 & SH4 & CP4 & F32 & F64 & F96
                 & AP1 & AP2 & DJ12 & P1A & P2A & BO & BU & EC2 & EU2 & OFB & OLEN & TOUT & ULEN & ULR).
  destruct (ASTA_unpack RT Σ4 _ _ c' Hc4) as (ms4 & (g0 & g1 & g2 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & g3 & g4 & g5 & g6 & F4 & fc4 & ->) & Hc4'). clear Hc4.
  set (usp := bv_unsigned sp) in *.

  destruct (model_run RT AF OUT_rep ERR_rep IO_FP ERR_loc OUT_loc IO_img C2 UNC NEEDS CBD usp spa lo Fr (rt_sp0 RT Σ) d (Z.of_nat (length bs)) bs (rt_live RT Σ) m s0 ra
              LOW LOR SPT SP0 (conj SP0W (proj2 SP0R)) SPA SPA1 SPA2 FR64 FSEG FPL GFLO INR eq_refl D0 G_c0 RA BD LIB0 ERR0 SSP0 LIVE0 PAY (rt_credit RT Σ) CRED
              out tout rc uout ulen rc2 EC2 EU2 OFB OLEN (proj2 TOUT) ULEN) as [HX ZEQ].
  change (map bv_unsigned bs) with (d8 bs) in HXN. rewrite HX in HXN.
  destruct (Z.eqb_spec (n3 (Z.of_nat (length bs))) ulen) as [EQ1|EQ1]; [| discriminate HXN]. cbn [negb] in HXN.
  destruct (zlist_eqb (datz bs) (norm8 (bufC uout (n3 (Z.of_nat (length bs)))))) eqn:EQ2; [| discriminate HXN]. clear HXN.
  pose proof (proj1 ZEQ eq_refl) as EQB. clear ZEQ EQ2.

  pose proof FP4 as ((_ & SLG & _) & _ & STAT4).
  lazymatch type of SLG with rw_cells _ _ _ (?c0 :: ?c1 :: ?rest) =>
    pose proof (proj1 (rw_cells_app m4 _ [c0] (c1 :: rest)) SLG) as [_ SLG2] end.
  cbn [cells_size csize Nat.add] in SLG2.
  lazymatch type of SLG2 with rw_cells _ _ _ (?c1 :: ?rest) =>
    pose proof (proj1 (rw_cells_app m4 _ [c1] rest) SLG2) as [SL32 _] end.
  replace (spa + 24 + Z.of_nat 8) with (spa + 32) in SL32 by lia.
  pose proof (fz_wHw usp spa Fr gp (wz TP_A) ltac:(unfold SEGTOP_A in FSEG; lia) FR64 FPL ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul)
                d (Z.of_nat (length bs)) (cl (Z.of_nat (length bs))) p1 rc2 ulen g0 g1 g2 k1 k2 k3 k4 k5 k6 k7 g3 g4 g5 g6 F4 fc4 m4
                ULR ltac:(ul) STAT4 (proj1 SL32) (proj1 F96) MI4) as W.
  unfold FZS in Hc4'. fold (n3 (Z.of_nat (length bs))) in W. to_cps RT AF W c' Hc4' Σ4 MST. intros c5 Hc5.
  destruct (ASTA_unpack RT Σ4 _ _ c5 Hc5) as (ms5 & CASE & Hc5'). clear Hc5 Hc4'.
  destruct CASE as [(WEQ & ->)|[(WNE & NE & ->)|(WNE & _ & ->)]].
  { (* the fixed asan build: uncompress returned Z_MEM_ERROR by the binary's word test: the free path (fz_back_cps). *)
    apply (fz_back_cps RT AF OUT_rep ERR_rep IO_FP ERR_loc OUT_loc IO_img C2 UNC NEEDS CBD F0 fs0 gp usp spa lo Fr (rt_sp0 RT Σ) d (Z.of_nat (length bs)) bs (rt_live RT Σ) m
             s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra LOW LOR SPT SP0 (conj SP0W (proj2 SP0R)) SPA SPA1 SPA2 FR64 FSEG FPL GFLO INR eq_refl D0 G_c0 RA BD LIB0 ERR0 SSP0 LIVE0 PAY (rt_credit RT Σ) CRED
             Σ4 m4 p1 p2 out j32 tout ulen _ g0 g1 g2 (wint rc2) k1 k2 k3 k4 k5 k6 k7 g3 g4 g5 g6 (wz (-4)) (wz (Fr + 64)) F4 fc4
             ltac:(split; [exact ART4| split; [exact MI4| split; [exact ST4| split; [exact LV4| split; [exact FRS4| split; [exact SP4| split; [exact FP4| split; [exact SH4| split; [exact CP4| split; [exact AP1| split; [exact AP2| split; [exact DJ12| split; [exact P1A| exact P2A]]]]]]]]]]]]])
             F32 F64 F96 BO OFB OLEN TOUT CR4 LMAX T c5 Hc5').
    intros c8 EQ. refine (FIN c8 Σ4 _ _ EQ).
    clear - CR4 INR. unfold cl, n3 in *. rewrite (zc_bound_eqn (Z.of_nat (length bs) + -3)) in * by ul.
    unfold FUZZ_COST, mcost, ZHC_C2_COST, ZHC_U2_COST, ZCA_BLK_COST, ZA_DEFL_COSTC, ZA_INFL_COSTC, ZA_END_COST in *. change (2 ^ 34) with 17179869184.
    repeat match goal with |- context [if ?c then _ else _] => destruct c | H : context [if ?c then _ else _] |- _ => destruct c end; ul. }
  { exfalso. exact (NE EQ1). }

  apply (fz_cmp_cps RT AF OUT_rep ERR_rep IO_FP ERR_loc OUT_loc IO_img C2 UNC NEEDS CBD F0 fs0 gp usp spa lo Fr (rt_sp0 RT Σ) d (Z.of_nat (length bs)) bs (rt_live RT Σ) m
           s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra LOW LOR SPT SP0 (conj SP0W (proj2 SP0R)) SPA SPA1 SPA2 FR64 FSEG FPL GFLO INR eq_refl D0 G_c0 RA BD LIB0 ERR0 SSP0 LIVE0 PAY (rt_credit RT Σ) CRED
           Σ4 m4 p1 p2 out uout j32 tout ulen g0 g1 g2 (wz ulen) k1 k3 k4 k5 k6 k7 g3 g4 g5 g6 F4 fc4
           ltac:(split; [exact ART4| split; [exact MI4| split; [exact ST4| split; [exact LV4| split; [exact FRS4| split; [exact SP4| split; [exact FP4| split; [exact SH4| split; [exact CP4| split; [exact AP1| split; [exact AP2| split; [exact DJ12| split; [exact P1A| exact P2A]]]]]]]]]]]]])
           F32 F64 F96 BO BU ULEN T c5 Hc5').
  intros c6 (v & m6 & Hc6 & CMP & MD6 & F32_6 & F64_6 & F96_6 & BO6 & BU6).
  destruct (ASTA_unpack RT Σ4 _ _ c6 Hc6) as (ms6 & (h0 & h1 & h2 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & h3 & h4 & h5 & h6 & F6 & fc6 & ->) & Hc6'). clear Hc6.
  assert (V0 : v = wz 0) by (apply CMP; exact EQB).

  pose proof (fz_wJ usp spa Fr gp (wz TP_A) ltac:(unfold SEGTOP_A in FSEG; lia) FR64 FPL ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul)
                v (wz 0x84f7c) h0 h1 h2 i1 i2 i3 i4 i5 i6 i7 (wz Fr) (wz p1) (wz ZHC_DATALEN_HI) (wz (cl (Z.of_nat (length bs)))) (wz ZHC_DATA_HI) (wz (-4)) (wz (Fr + 64)) (wz SHB)
                h3 h4 h5 h6 F6 fc6 m6) as W.
  unfold FZS in Hc6'. to_cps RT AF W c6 Hc6' Σ4 MST. intros c7 Hc7.
  destruct (ASTA_unpack RT Σ4 _ _ c7 Hc7) as (ms7 & CASE & Hc7'). clear Hc7 Hc6'.
  destruct CASE as [(NE & ->)|(_ & ->)]; [exfalso; apply NE; rewrite V0; apply unsigned_lit; lia|].

  apply (fz_back_cps RT AF OUT_rep ERR_rep IO_FP ERR_loc OUT_loc IO_img C2 UNC NEEDS CBD F0 fs0 gp usp spa lo Fr (rt_sp0 RT Σ) d (Z.of_nat (length bs)) bs (rt_live RT Σ) m
           s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra LOW LOR SPT SP0 (conj SP0W (proj2 SP0R)) SPA SPA1 SPA2 FR64 FSEG FPL GFLO INR eq_refl D0 G_c0 RA BD LIB0 ERR0 SSP0 LIVE0 PAY (rt_credit RT Σ) CRED
           Σ4 m6 p1 p2 out j32 tout ulen (wz 0x84f7c) h0 h1 h2 v i1 i2 i3 i4 i5 i6 i7 h3 h4 h5 h6 (wz (-4)) (wz (Fr + 64)) F6 fc6 MD6 F32_6 F64_6 F96_6 BO6 OFB OLEN TOUT CR4 LMAX T c7 Hc7').
  intros c8 EQ. refine (FIN c8 Σ4 _ _ EQ).
  clear - CR4 INR. unfold cl, n3 in *. rewrite (zc_bound_eqn (Z.of_nat (length bs) + -3)) in * by ul.
  unfold FUZZ_COST, mcost, ZHC_C2_COST, ZHC_U2_COST, ZCA_BLK_COST, ZA_DEFL_COSTC, ZA_INFL_COSTC, ZA_END_COST in *. change (2 ^ 34) with 17179869184.
  repeat match goal with |- context [if ?c then _ else _] => destruct c | H : context [if ?c then _ else _] |- _ => destruct c end; ul.
Qed.

Theorem fuzz_one_exit_proofA : forall (XE : mem -> Prop) (XE_FP : list (Z * Z)),
  xe_ok IO_FP XE XE_FP -> ckexit_contract RT OUT_rep ERR_rep XE -> fuzz_one_exit RT OUT_rep ERR_rep LIB_A XE XE_FP.
Proof using NOCK.
  (* the exit path needs harness_exit = Some msg, which NoCkFail rules out *)
  intros XE XE_FP _ _. unfold fuzz_one_exit. intros. exfalso.
  eapply (harness_exit_never NOCK). eassumption.
Qed.

Theorem fuzz_one_proofA : fuzz_one_cps RT OUT_rep ERR_rep IO_FP LIB_A.
Proof using AF ERR_loc OUT_loc IO_img C2 UNC NEEDS CBD NOCK.
  split; [exact fuzz_one_ret_proofA| exact fuzz_one_exit_proofA].
Qed.
End Main.
