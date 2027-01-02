(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(* kreplay: replayed numerals moved to the unpatched link *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit Zg_sto_model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_tr_kit Z_defl_iface Z_fw_model Zg_fw_model Z_ukit Z_adler32 Zg_adler32_iface Z_readbuf Z_infl_pure2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz FillWinModel AdlerModel RefDeflStored1.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UCrc_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
(* kr_t_Zg_readbuf: the encoded 1.3.1 proofs, dropped with them *)
Set Printing Width 4000.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).



Lemma skipn_cons_nth_z : forall (l : list Z) k d, (k < length l)%nat -> skipn k l = nth k l d :: skipn (S k) l.
Proof.
  induction l as [|x l IH]; intros k d Hk; cbn in Hk; [lia|].
  destruct k as [|k]; cbn; [reflexivity|]. apply IH. lia.
Qed.

Lemma slice_nat_of_list : forall (l : list Z) n k, (k + n <= length l)%nat ->
  arr_slice_nat (arr_of_list l) (Z.of_nat k) n = firstn n (skipn k l).
Proof.
  intros l n. induction n as [|n IH]; intros k Hk.
  - reflexivity.
  - cbn [arr_slice_nat].
    replace (Z.of_nat k + 1) with (Z.of_nat (S k)) by lia.
    rewrite (IH (S k)) by lia.
    rewrite (arr_get_of_list_nth l (Z.of_nat k)) by lia.
    rewrite Nat2Z.id.
    rewrite (skipn_cons_nth_z l k 0) by lia.
    reflexivity.
Qed.

Lemma map_firstn_w : forall {A B} (f : A -> B) n (l : list A), map f (firstn n l) = firstn n (map f l).
Proof.
  intros A B f n. induction n as [|n IH]; intros [|x l]; cbn; try reflexivity.
  rewrite IH. reflexivity.
Qed.

Lemma map_skipn_w : forall {A B} (f : A -> B) n (l : list A), map f (skipn n l) = skipn n (map f l).
Proof.
  intros A B f n. induction n as [|n IH]; intros [|x l]; cbn; try reflexivity.
  apply IH.
Qed.

Lemma din_slice_eq : forall (inp : list Z) (i n : Z), 0 <= i -> 0 <= n -> i + n <= zlength inp ->
  zb8 (arr_slice (arr_of_list inp) i n) = firstn (Z.to_nat n) (skipn (Z.to_nat i) (zb8 inp)).
Proof.
  intros inp i n Hi Hn Hb. unfold zlength in Hb.
  assert (Hk : Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; lia).
  assert (Hlen : (Z.to_nat i + Z.to_nat n <= length inp)%nat).
  { apply Nat2Z.inj_le. rewrite Nat2Z.inj_add, !Z2Nat.id by lia. lia. }
  unfold arr_slice.
  replace (arr_slice_nat (arr_of_list inp) i (Z.to_nat n))
    with (arr_slice_nat (arr_of_list inp) (Z.of_nat (Z.to_nat i)) (Z.to_nat n)) by (rewrite Hk; reflexivity).
  rewrite slice_nat_of_list by exact Hlen.
  unfold zb8. rewrite map_firstn_w, map_skipn_w. reflexivity.
Qed.

Lemma din_bytes : forall m L inp i n, din m L inp -> 0 <= i -> 0 < n -> i + n <= zlength inp ->
  bytes_at usegs m (dl_NI L + i) (zb8 (arr_slice (arr_of_list inp) i n)).
Proof.
  intros m L inp i n Hd Hi Hn1 Hb. unfold din in Hd.
  destruct Hd as [E|Hd]; [subst inp; unfold zlength in Hb; cbn in Hb; lia|].
  assert (Hn : 0 <= n) by lia.
  rewrite din_slice_eq by assumption.
  pose proof (Z2Nat.id i Hi) as Hk.
  assert (Hlen : (Z.to_nat i + Z.to_nat n <= length inp)%nat).
  { unfold zlength in Hb. apply Nat2Z.inj_le. rewrite Nat2Z.inj_add, !Z2Nat.id by lia. lia. }
  assert (EQ : firstn (Z.to_nat i) (zb8 inp) ++ (firstn (Z.to_nat n) (skipn (Z.to_nat i) (zb8 inp))
                 ++ skipn (Z.to_nat n + Z.to_nat i) (zb8 inp)) = zb8 inp).
  { rewrite <- skipn_skipn, firstn_skipn, firstn_skipn. reflexivity. }
  rewrite <- EQ in Hd.
  apply bytes_at_app in Hd. destruct Hd as [_ Hd].
  apply bytes_at_app in Hd. destruct Hd as [Hq _].
  assert (Lp : length (firstn (Z.to_nat i) (zb8 inp)) = Z.to_nat i).
  { rewrite length_firstn, zb8_length. apply Nat.min_l. lia. }
  rewrite Lp, Z2Nat.id in Hq by lia.
  exact Hq.
Qed.

Lemma av8_upd_slice : forall (a : arr) (N off : Z) (l : list Z), 0 <= off -> off + zlength l <= N -> N <= arr_len a ->
  av8 (arr_upd a off l) N = firstn (Z.to_nat off) (av8 a N) ++ zb8 l ++ skipn (Z.to_nat off + length l) (av8 a N).
Proof.
  intros a N off l Ho Hb HN.
  assert (Hl : Z.of_nat (length l) = zlength l) by reflexivity.
  assert (HL1 : length (av8 a N) = Z.to_nat N) by apply av8_length.
  assert (HL2 : length (av8 (arr_upd a off l) N) = Z.to_nat N) by apply av8_length.
  assert (A1 : forall (b : arr) (j : nat), (j < Z.to_nat N)%nat -> nth_error (av8 b N) j = Some (Z_to_bv 8 (arr_get b (Z.of_nat j)))).
  { intros b j Hj. pose proof (av8_nth b N (Z.of_nat j) ltac:(lia)) as H. rewrite Nat2Z.id in H. exact H. }
  apply nth_error_ext. intro k.
  destruct (Nat.ltb_spec k (Z.to_nat N)) as [Hk|Hk].
  - assert (Hkz : 0 <= Z.of_nat k < N) by lia.
    rewrite A1 by lia. rewrite arr_get_upd with (d := 0).
    destruct (Nat.ltb_spec k (Z.to_nat off)) as [K1|K1].
    + rewrite nth_error_app1 by (rewrite length_firstn; lia).
      rewrite nth_error_firstn. destruct (Nat.ltb_spec k (Z.to_nat off)); [|lia].
      rewrite A1 by lia.
      assert (E : ((off <=? Z.of_nat k) && (Z.of_nat k <? off + zlength l) && arr_inb a (Z.of_nat k)) = false).
      { destruct (Z.leb_spec off (Z.of_nat k)); [lia|reflexivity]. }
      rewrite E. reflexivity.
    + rewrite nth_error_app2 by (rewrite length_firstn; lia). rewrite length_firstn.
      replace (Nat.min (Z.to_nat off) (length (av8 a N))) with (Z.to_nat off) by lia.
      destruct (Nat.ltb_spec (k - Z.to_nat off) (length l)) as [K2|K2].
      * rewrite nth_error_app1 by (rewrite zb8_length; lia).
        assert (E : ((off <=? Z.of_nat k) && (Z.of_nat k <? off + zlength l) && arr_inb a (Z.of_nat k)) = true).
        { unfold arr_inb. unfold zlength in *. rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt. repeat split; lia. }
        rewrite E. unfold zb8. rewrite nth_error_map.
        assert (Hnth : nth_error l (k - Z.to_nat off) = Some (nth (Z.to_nat (Z.of_nat k - off)) l 0)).
        { replace (Z.to_nat (Z.of_nat k - off)) with ((k - Z.to_nat off)%nat) by lia. rewrite nth_error_nth' with (d := 0) by lia. reflexivity. }
        rewrite Hnth. cbn [option_map]. reflexivity.
      * rewrite nth_error_app2 by (rewrite zb8_length; lia). rewrite zb8_length.
        rewrite nth_error_skipn.
        replace (Z.to_nat off + length l + (k - Z.to_nat off - length l))%nat with k by lia.
        rewrite A1 by lia.
        assert (E : ((off <=? Z.of_nat k) && (Z.of_nat k <? off + zlength l) && arr_inb a (Z.of_nat k)) = false).
        { unfold zlength in *. destruct (Z.ltb_spec (Z.of_nat k) (off + Z.of_nat (length l))); [lia|]. rewrite Bool.andb_false_r, Bool.andb_false_l. reflexivity. }
        rewrite E. reflexivity.
  - rewrite (proj2 (nth_error_None _ _)) by lia.
    symmetry. apply nth_error_None. rewrite !length_app, length_firstn, zb8_length, length_skipn. lia.
Qed.

Ltac set_x12 v E :=
  lazymatch goal with
  | |- evt ?sg ?Q (MS (TNode ?Lt None (TNode (TNode ?A ?o4 (TNode ?B (Some ?old) ?C)) ?o2 ?D)) ?F ?pc ?fc ?rv ?m ?rom) =>
      replace (MS (TNode Lt None (TNode (TNode A o4 (TNode B (Some old) C)) o2 D)) F pc fc rv m rom)
         with (MS (TNode Lt None (TNode (TNode A o4 (TNode B (Some v) C)) o2 D)) F pc fc rv m rom) by (rewrite E; reflexivity)
  end.

Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into id end.

Definition read_buf_win_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (X : deflate_state) (off more : Z) (inp : list Z) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (snd (read_buf X (RB_window off) more))) a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_Aw L, dl_Aw L + DS_WIN)] m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ DREP m' L (fst (read_buf X (RB_window off) more)) /\ din m' L inp.

Definition boxedP (P : Prop) : Prop := P.

Definition memcpyZk_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (D S n : Z) (src : list byte) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(D, D + n)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ rw_cells usegs m' D [CB (Z.to_nat n) src]
    /\ bytes_at usegs m' S src
    /\ (forall A cs, boxedP (rw_cells usegs m A cs) -> disjoint_from [(D, D + n)] A (Z.of_nat (cells_size cs)) -> rw_cells usegs m' A cs)
    /\ (forall A bs, boxedP (u8arr usegs m A bs) -> disjoint_from [(D, D + n)] A (Z.of_nat (length bs)) -> u8arr usegs m' A bs).

Lemma memcpy_Zk : forall (D S n : Z) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (src junk : list byte),
  bytes_at usegs m S src -> length src = Z.to_nat n ->
  rw_cells usegs m D [CB (Z.to_nat n) junk] ->
  (S + n <= D \/ D + n <= S) -> mem_inv usegs m ->
  0 <= n < 2^64 -> 0 <= D < 2^64 -> 0 <= S < 2^64 ->
  evt usegs (memcpyZk_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc D S n src m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz S) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr Symbols.Ubsan.s_memcpy)) fc None m (seg_rom usegs)).
Proof.
  intros until junk. intros SRC LEN DST SEP MI Hn HD HS.
  eapply evt_mono. { eapply memcpy_Z; eassumption. }
  intros ms' (t0' & t1' & t2' & a1 & a2 & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & R & B).
  exists t0', t1', t2', a1, a2, a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  refine (conj E (conj MU (conj WM (conj MI' (conj R (conj B (conj _ _))))))).
  - intros A cs H Hd. unfold boxedP in H. eapply rw_cells_transport; [ exact H | exact MU | exact WM | exact Hd ].
  - intros A bs H Hd. unfold boxedP in H. eapply u8arr_transport; [ exact H | exact MU | exact WM | exact Hd ].
Qed.

Lemma dfrom_sub : forall W a n b k, disjoint_from W a n -> a <= b -> b + k <= a + n -> disjoint_from W b k.
Proof.
  induction W as [|[l h] W IH]; cbn [disjoint_from]; intros a n b k H1 H2 H3; [exact I|].
  destruct H1 as [H1 H4]. split; [lia| eapply IH; eauto].
Qed.

Lemma wz_wrap64_rb : forall x, wz (wrap64 x) = wz x.
Proof.
  intros x. unfold wrap64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N]. apply Z.mod_mod. lia.
Qed.

Lemma DST_winupd : forall W m m' L X w,
  DST m L X -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (dl_As L) DS_SIZE -> disjoint_from W (dl_Ap L) (2 * DS_NPREV) ->
  disjoint_from W (dl_Ah L) (2 * DS_NHEAD) -> disjoint_from W (dl_Ab L) DS_PEND ->
  u8arr usegs m' (dl_Aw L) (av8 w DS_WIN) -> arr_len w = DS_WIN ->
  DST m' L (set_window X w).
Proof.
  intros W m m' L X w HD MU WM DA DP DH DB HW HL.
  destruct HD as [HA HB HC HDd Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay].
  constructor.
  - refine (dsA_munch m m' L X W HA MU WM _); eapply dfrom_sub; [exact DA | lia | lia].
  - refine (dsB_munch m m' L X W HB MU WM _); eapply dfrom_sub; [exact DA | lia | lia].
  - refine (dsC_munch m m' L X W HC MU WM _); eapply dfrom_sub; [exact DA | lia | lia].
  - refine (dsD_munch m m' L X W HDd MU WM _); eapply dfrom_sub; [exact DA | lia | lia].
  - refine (dlt_munch m m' L X W Hlt MU WM _); eapply dfrom_sub; [exact DA | lia | lia].
  - refine (ddt_munch m m' L X W Hdt MU WM _); eapply dfrom_sub; [exact DA | lia | lia].
  - refine (dbt_munch m m' L X W Hbt MU WM _); eapply dfrom_sub; [exact DA | lia | lia].
  - refine (dblc_munch m m' L X W Hblc MU WM _); eapply dfrom_sub; [exact DA | lia | lia].
  - refine (dheap_munch m m' L X W Hheap MU WM _); eapply dfrom_sub; [exact DA | lia | lia].
  - refine (ddep_munch m m' L X W Hdep MU WM _); eapply dfrom_sub; [exact DA | lia | lia].
  - exact HW.
  - refine (dprev_munch m m' L X W Hprev MU WM _); eapply dfrom_sub; [exact DP | lia | lia].
  - refine (dhead_munch m m' L X W Hhead MU WM _); eapply dfrom_sub; [exact DH | lia | lia].
  - refine (dpend_munch m m' L X W Hpend MU WM _); eapply dfrom_sub; [exact DB | lia | lia].
  - destruct Hlens. constructor; first [exact HL | assumption].
  - exact Hlay.
Qed.

Lemma slice_range_rb : forall inp i n, Forall (fun b => 0 <= b < 256) inp -> 0 <= i -> 0 <= n -> i + n <= zlength inp ->
  Forall (fun b => 0 <= b < 256) (arr_slice (arr_of_list inp) i n).
Proof.
  intros inp i n HF Hi Hn Hb. unfold zlength in Hb. unfold arr_slice.
  replace i with (Z.of_nat (Z.to_nat i)) by lia. rewrite slice_nat_of_list by lia.
  apply Forall_firstn, Forall_skipn, HF.
Qed.

Lemma map_unsigned_zb8_rb : forall l, Forall (fun b => 0 <= b < 256) l -> map (fun b : byte => bv_unsigned b) (zb8 l) = l.
Proof.
  intros l HF. unfold zb8. rewrite map_map. induction HF as [|x l Hx HF IH]; cbn; [reflexivity|].
  rewrite IH. f_equal. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N]. apply Z.mod_small. lia.
Qed.

Definition adler32_postU (ra : word) (spz : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (v lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra (wz spz) gp tp t0 t1 t2 s0 s1 (wz v) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, spz)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo spz.

Lemma adler32_callU : adler32_stmt -> forall (adler B lo : Z) (d : list byte)
         (ra : word) (spz : Z) (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (nv : word),
    nv = wz (Z.of_nat (length d)) -> 0 <= spz ->
    0 <= adler < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^63 -> Z.of_nat (length d) < 2^32 ->
    bytes_at usegs m B d -> mem_inv usegs m ->
    stk usegs m lo spz -> lo <= spz - 128 -> spz < 2^63 ->
    (B + Z.of_nat (length d) <= lo \/ spz <= B) ->
    evt usegs (adler32_postU ra spz gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_z_spec adler B d) lo m)
      (MS (mkR ra (wz spz) gp tp t0 t1 t2 s0 s1 (wz adler) (wz B) nv a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_ADLER32) fc None m (seg_rom usegs)).
Proof.
  intros HA adler B lo d ra spz gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m nv Hnv Hsp H1 H2 H3 H4 H5 H6 H7 H8 H9 H10.
  subst nv. assert (Eu : bv_unsigned (wz spz) = spz) by (apply unsigned_lit; lia).
  eapply evt_mono.
  { refine (HA ra (wz spz) gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m adler B lo d H1 H2 H3 H4 H5 H6 _ _ _ _); rewrite Eu; assumption. }
  intros ms' (t0' & t1' & t2' & a1 & a2 & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI & ST).
  rewrite Eu in MU, ST.
  exists t0', t1', t2', a1, a2, a3', a4', a5', a6', a7', t3', t4', t5', t6', m'. exact (conj E (conj MU (conj WM (conj MI ST)))).
Qed.

Lemma crc32_callU : crc32_stmtU -> forall (adler B lo : Z) (d : list byte)
         (ra : word) (spz : Z) (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (nv : word),
    nv = wz (Z.of_nat (length d)) -> 0 <= spz ->
    0 <= adler < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^63 -> Z.of_nat (length d) < 2^32 ->
    bytes_at usegs m B d -> mem_inv usegs m ->
    stk usegs m lo spz -> lo <= spz - 128 -> spz < 2^63 ->
    (B + Z.of_nat (length d) <= lo \/ spz <= B) ->
    evt usegs (adler32_postU ra spz gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_upd adler (map (fun b : byte => bv_unsigned b) d)) lo m)
      (MS (mkR ra (wz spz) gp tp t0 t1 t2 s0 s1 (wz adler) (wz B) nv a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_CRC32) fc None m (seg_rom usegs)).
Proof.
  intros HA adler B lo d ra spz gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m nv Hnv Hsp H1 H2 H3 H4 H5 H6 H7 H8 H9 H10.
  subst nv. assert (Eu : bv_unsigned (wz spz) = spz) by (apply unsigned_lit; lia).
  eapply evt_mono.
  { refine (HA adler B lo d ra (wz spz) gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m H1 H2 H3 H4 H5 H6 _ _ _ _); rewrite Eu; assumption. }
  intros ms' (t0' & t1' & t2' & a1 & a2 & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI & ST).
  rewrite Eu in MU, ST.
  exists t0', t1', t2', a1, a2, a3', a4', a5', a6', a7', t3', t4', t5', t6', m'. exact (conj E (conj MU (conj WM (conj MI ST)))).
Qed.

(*         r5 (Z_drep r18): a state block's separation from the stream is the layout's apart fact (it was implied by
   blocks below lo and the stream above sp); one block's fact at a time, so lia's context stays small. *)
Ltac rb_Ssep L Hlay :=
  first [ lia
        | (let X := fresh "SX" in pose proof (lo_Ss L Hlay) as X; unfold apart in X; lia)
        | (let X := fresh "SX" in pose proof (lo_Sp L Hlay) as X; unfold apart in X; lia)
        | (let X := fresh "SX" in pose proof (lo_Sh L Hlay) as X; unfold apart in X; lia)
        | (let X := fresh "SX" in pose proof (lo_Sb L Hlay) as X; unfold apart in X; lia)
        | (let X := fresh "SX" in pose proof (lo_Sw L Hlay) as X; unfold apart in X; lia) ].
(* A state block against a footprint W, one interval at a time: linear (the frame), one disjunction already in context
   (the output's io_* facts), or one stream fact; never lia over every disjunction at once (that branch cost 656 s). *)
Ltac rb_Sone L Hlay :=
  first [ (let X := fresh "SX" in pose proof (lo_Ss L Hlay) as X; unfold apart in X; destruct X; lia)
        | (let X := fresh "SX" in pose proof (lo_Sp L Hlay) as X; unfold apart in X; destruct X; lia)
        | (let X := fresh "SX" in pose proof (lo_Sh L Hlay) as X; unfold apart in X; destruct X; lia)
        | (let X := fresh "SX" in pose proof (lo_Sb L Hlay) as X; unfold apart in X; destruct X; lia)
        | (let X := fresh "SX" in pose proof (lo_Sw L Hlay) as X; unfold apart in X; destruct X; lia) ].
Ltac rb_blk L Hlay :=
  cbn [disjoint_from]; repeat match goal with |- _ /\ _ => split end;
  try exact I;
  first [ solve [ repeat match goal with H' : _ \/ _ |- _ => clear H' end; lia ]
        | solve [ match goal with H : _ \/ _ |- _ => revert H; repeat match goal with H' : _ \/ _ |- _ => clear H' end; intro H; destruct H; lia end ]
        | solve [ repeat match goal with H' : _ \/ _ |- _ => clear H' end; rb_Sone L Hlay ] ].

Section RB.
Hypothesis HADL : adler32_stmt.
Hypothesis HCRC : crc32_stmtU.

Lemma read_buf_win_spec : forall (L : dlay) (X : deflate_state) (inp : list Z) (nout lo more off D : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREP m L X -> din m L inp -> din_tie inp X -> mem_inv usegs m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_READBUF_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_below L lo (bv_unsigned sp) -> dio_sep L (zlength inp) nout lo ->
  arr_len (ds_window X) = 65536 -> 0 <= off -> 0 <= more < 2^31 -> off + more <= 65536 ->
  0 <= ds_wrap X <= 2 -> (1 <= ds_wrap X -> 0 <= cs_adler (ds_strm X) < 2^64) ->
  0 <= cs_next_in (ds_strm X) -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  cs_next_in (ds_strm X) + cs_avail_in (ds_strm X) <= zlength inp ->
  0 <= cs_total_in (ds_strm X) < 2^64 ->
  D = dl_Aw L + off ->
  evt usegs (read_buf_win_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L X off more inp lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_S L)) (wz D) (wz more) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_READ_BUF) fc None m (seg_rom usegs)).
Proof using HADL HCRC.
  intros L X inp nout lo more off D ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H15 H16 H17 H18 H19 H20 H21.
  unfold Z_READBUF_STACK in H6.
  pose proof H8 as H8f. unfold dlay_below in H8. destruct H8 as (B1 & B2 & B3 & B4 & B5 & B6 & B8img & B8hi & B7 & B8NI).
  zstep.
  carve_frame 48%nat H5.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl usegs m) as WMo.
  do 5 step.
  step.
  destruct H1 as [Hz Hd].
  pose proof (dzs_munch m m0 L [(lo, bv_unsigned sp)] (ds_strm X) Hz MU WMo ltac:(cbn [disjoint_from]; unfold dbel_S in B7; lia)) as Hz0.
  destruct Hz as (p1 & p2 & p3 & resv & Hrw).
  destruct Hz0 as (q1 & q2 & q3 & qr & Hrw0).
  unfold zs_call_cells, zs_priv_cells in Hrw0.
  pose proof (rw_cells_bound _ _ _ _ Hrw) as RB.
  destruct RB as [_ RB]. unfold zs_call_cells in RB. cbn in RB.
  (*         r4 (Z_drep r18): the stream's non-NULL fact is lo_S's, no longer `sp <= dl_S L`; posed before the NULL check *)
  pose proof (st_lay _ _ _ _ Hd) as Hlay.
  pose proof (lo_S L Hlay) as LSF. destruct LSF as (LS1 & LS2 & LS3).
  let K := fresh "K" in if_cases K; [ exfalso; zify_cond K; rewrite ?unsigned_lit in K by lia; lia | ].
  assert (Hland : Z.land (dl_S L) 7 = 0).
  { change 7 with (Z.ones 3). rewrite Z.land_ones by lia. replace (2^3) with 8 by reflexivity. exact LS2. }
  zstep.
  zstep.
  rewrite Hland.
  zstep.
  replace (if negb (bv_eqb (wz 0) (wz 0)) then wz (symaddr (Symbols.Ubsan.s_read_buf + 0xf0)%Z) else wz (symaddr (Symbols.Ubsan.s_read_buf + 0x28)%Z)) with (wz (symaddr (Symbols.Ubsan.s_read_buf + 0x28)%Z)) by reflexivity.
  zstep.
  pose proof Hrw0 as Hrw0c.
  zs.
  zstep.
  zstep.
  let K1 := fresh "K1" in if_cases K1.
  all: zstep.
  2: zstep.
  all: let K2 := fresh "K2" in if_cases K2.
  all: try (pose proof K1 as K1z; zify_cond K1z; rewrite ?unsigned_lit in K1z by lia).
  all: try (pose proof K2 as K2z; zify_cond K2z; rewrite ?unsigned_lit in K2z by lia).
  all: lazymatch goal with K2 : bv_eqb _ _ = true |- _ => ((try cbv_concl_iota); zstep; do 7 zs;
  assert (Hn0 : rb_len X more = 0) by (unfold rb_len; destruct (more <? cs_avail_in (ds_strm X)) eqn:E; [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]; lia);
  (try assert (Hav : cs_avail_in (ds_strm X) = 0) by lia);
  (try assert (Ew : wz more = wz 0) by (assert (Hm : more = 0) by lia; rewrite Hm; reflexivity));
  pose proof (read_buf_small X off more) as RS; destruct RS as [RS1 _];
  assert (Hsnd : snd (read_buf X (RB_window off) more) = 0) by (rewrite RS1; exact Hn0);
  apply evt_done; unfold read_buf_win_post; rewrite Hsnd; (try rewrite Hav); (try rewrite Ew); do 15 eexists; split; [reflexivity|];
  split; [ apply munch_weaken with (W := [(lo, bv_unsigned sp)]); [ intros x Hx; cbn [outside] in *; intuition | exact MU ] | ];
  split; [ exact WMo | ]; split; [ exact H4 | ]; split;
  [ match goal with FRX : rw_cells _ _ _ _ |- _ => release_frame FRX H5 (bv_unsigned sp) end; assumption
  | assert (Hfst : (read_buf X (RB_window off) more).1 = X) by (unfold read_buf; cbv zeta; unfold rb_len in Hn0; rewrite Hn0; reflexivity);
    rewrite Hfst;
    assert (Hz : dzs m L (ds_strm X)) by (exists p1, p2, p3, resv; exact Hrw);
    pose proof (dzs_munch m m0 L [(lo, bv_unsigned sp)] (ds_strm X) Hz MU WMo ltac:(cbn [disjoint_from]; unfold dbel_S in B7; lia)) as Hz1;
    split;
    [ split; [exact Hz1 | ];
      eapply DST_agree; [ exact Hd | ];
      eapply ag_blocks_munch with (W := [(lo, bv_unsigned sp)]); [ exact Hlay | exact MU | exact WMo | | | | | ];
      cbn [disjoint_from]; lia
    | unfold din in H2 |- *; destruct H2 as [E2|H2]; [left; exact E2| right]; eapply bytes_at_transport; [ exact H2 | exact MU | ];
      pose proof (dio_below_NI _ _ _ _ _ H9 H8f) as IN; rewrite zb8_length; unfold zlength in IN; cbn [disjoint_from]; lia ] ]) | _ => idtac end.
  all: (pose proof (munch_weaken [(lo, bv_unsigned sp)] [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_Aw L, dl_Aw L + DS_WIN)] m m0
          ltac:(intros x Hx; cbn [outside] in *; intuition) MU) as MU3;
        pose proof (munch_weaken [(lo, bv_unsigned sp)] [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112)] m m0
          ltac:(intros x Hx; cbn [outside] in *; intuition) MU) as MUs;
        clear MU).
  all: (zs; zs; step; zs; zs).
  all: (zs; zs; zs).
  all: (assert (Hmod1 : cs_avail_in (ds_strm X) <= more -> cs_avail_in (ds_strm X) mod 4294967296 = rb_len X more)
          by (intros; unfold rb_len; destruct (more <? cs_avail_in (ds_strm X)) eqn:E; [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]; rewrite Z.mod_small by lia; lia);
        assert (Hmod2 : more <= cs_avail_in (ds_strm X) -> more mod 4294967296 = rb_len X more)
          by (intros; unfold rb_len; destruct (more <? cs_avail_in (ds_strm X)) eqn:E; [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]; rewrite Z.mod_small by lia; lia);
        first [ rewrite (Hmod1 ltac:(lia)) | rewrite (Hmod2 ltac:(lia)) ]; clear Hmod1 Hmod2).
  all: (assert (Hnpos : 0 < rb_len X more) by (unfold rb_len; destruct (more <? cs_avail_in (ds_strm X)) eqn:E; [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]; lia);
        assert (Hnle : rb_len X more <= cs_avail_in (ds_strm X)) by (unfold rb_len; destruct (more <? cs_avail_in (ds_strm X)) eqn:E; [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]; lia);
        assert (Hnm : rb_len X more <= more) by (unfold rb_len; destruct (more <? cs_avail_in (ds_strm X)) eqn:E; [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]; lia);
        pose proof (bv_unsigned_in_range 64 sp) as Hspr; unfold bv_modulus in Hspr; cbn in Hspr;
        destruct (lo_w L Hlay) as (w1 & _ & w2 & _);
        destruct (io_ni _ _ _ _ H9) as (IN0 & _);
        pose proof (io_iw _ _ _ _ H9) as IW;
        unfold zlength in H19, IW;
        (*         r5 (Z_drep r18): io_ni no longer bounds the input below lo; its no-wrap use is NHl (linear, the
           input is non-empty here), and its separations are posed only in the transports that need them *)
        assert (NHl : dl_NI L + Z.of_nat (length inp) < 2^64)
          by (destruct (io_nhi _ _ _ _ H9) as [NH0|NH0]; unfold zlength in NH0; lia);
        pose proof (din_bytes m L inp (cs_next_in (ds_strm X)) (rb_len X more) H2 H17 ltac:(lia) ltac:(unfold zlength; lia)) as Hsrc0;
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
          pose proof (dwin_munch m mm L X _ (st_win _ _ _ _ Hd) MUs WMo ltac:(cbn [disjoint_from]; pose proof (lo_Sw L Hlay) as LSwx; unfold apart in LSwx; lia)) as Hw1 end;
        destruct (u8arr_split3 _ (dl_Aw L) _ (Z.to_nat off) (Z.to_nat (rb_len X more)) Hw1 ltac:(rewrite av8_length; lia)) as (O1 & O2 & O3); clear MUs; let T := type of Hrw0c in assert (Hbox : boxedP T) by exact Hrw0c; let T1 := type of O1 in assert (Ob1 : boxedP T1) by exact O1; let T3 := type of O3 in assert (Ob3 : boxedP T3) by exact O3).
  all: (call (memcpy_Zk _ _ _);
        [ eapply bytes_at_transport; [ exact Hsrc0 | exact MU3 | rewrite zb8_length, arr_slice_length'; rewrite Z2Nat.id by lia; cbn [disjoint_from];
            pose proof (dio_below_NI _ _ _ _ _ H9 H8f) as IN1; pose proof (io_iS _ _ _ _ H9) as ISx; unfold apart in ISx;
            unfold zlength in IN1, ISx; unfold apart in IW; destruct IW; lia ]
        | rewrite zb8_length, arr_slice_length'; reflexivity
        | replace D with (dl_Aw L + Z.of_nat (Z.to_nat off)) by (rewrite Z2Nat.id by lia; lia); exact O2
        | unfold apart in IW; destruct IW; lia
        | assumption
        | lia | lia | lia
        | idtac ]).
  all: (match goal with H : forall A cs, boxedP (rw_cells _ _ _ _) -> _ |- _ => rename H into Hxfer end; match goal with H : forall A bs, boxedP (u8arr _ _ _ _) -> _ |- _ => rename H into Hxfu end;
        lazymatch type of Hbox with boxedP (rw_cells _ _ _ ?cs) =>
          assert (Hrw2 := Hxfer _ cs Hbox ltac:(cbn [disjoint_from cells_size csize]; unfold zlength in *; pose proof (lo_Sw L Hlay) as LSwx; pose proof (io_oS _ _ _ _ H9) as OSx; unfold apart, zlength in LSwx, OSx; lia));  pose proof Hrw2 as Hrw2c end;
        assert (O1x := Hxfu _ _ Ob1 ltac:(cbn [disjoint_from]; rewrite ?length_firstn, ?length_skipn, ?av8_length; lia));
        assert (O3x := Hxfu _ _ Ob3 ltac:(cbn [disjoint_from]; rewrite ?length_firstn, ?length_skipn, ?av8_length; lia));
        apply rw_cells_of_u8arr in O1x; apply rw_cells_of_u8arr in O3x;
        rewrite length_firstn, av8_length, Nat.min_l in O1x by lia; rewrite length_skipn, av8_length in O3x).
  all: (assert (Es1 : cs_avail_in (ds_strm X) <= more -> wz (cs_avail_in (ds_strm X)) = wz (rb_len X more))
          by (intros; unfold rb_len; destruct (more <? cs_avail_in (ds_strm X)) eqn:E; [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]; f_equal; lia);
        assert (Es2 : more <= cs_avail_in (ds_strm X) -> wz more = wz (rb_len X more))
          by (intros; unfold rb_len; destruct (more <? cs_avail_in (ds_strm X)) eqn:E; [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]; f_equal; lia);
        first [ rewrite (Es1 ltac:(lia)) | rewrite (Es2 ltac:(lia)) ]; clear Es1 Es2).
  all: (lay_open Hlay; pose proof (lo_sw L Hlay) as LSW; pose proof (lo_Ss L Hlay) as LSs; pose proof (lo_Sw L Hlay) as LSw; unfold apart in LSW, LSs, LSw).
  all: (destruct Hd as [HdA HdB HdC HdD Hdlt Hddt Hdbt Hdblc Hdheap Hddep Hdwin Hdprev Hdhead Hdpend Hdlens Hdlay];
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
          pose proof (dsA_munch m mm L X _ HdA MU3 WMo ltac:(cbn [disjoint_from]; lia)) as HdA2 end).
  all: (destruct HdA2 as (hA1 & hA2 & hA3 & hA4 & hA5 & GA); unfold dsA_cells in GA).
  all: (destruct (lo_s L Hlay) as (As1 & As2 & _ & _);
        assert (AL2 : Z.land (dl_As L) 7 = 0) by (replace 7 with (Z.ones 3) by reflexivity; rewrite Z.land_ones by lia; change (2^3) with 8; lia);
        assert (AB2 : bv_eqb (wz (Z.land (dl_As L) 7)) (wz 0) = true) by (rewrite AL2; reflexivity)).
  all: (zs; zstep).
  all: (let K3 := fresh "K3" in if_cases K3).
  all: try (exfalso; zify_cond K3; rewrite ?unsigned_lit in K3 by lia; lia).
  all: (zstep; zstep; rewrite AB2; cbn [negb]; zs; zs; zstep).
  all: (let K4 := fresh "K4" in if_cases K4).
  all: try (exfalso; zify_cond K4; rewrite ?unsigned_lit in K4 by lia; lia).
  all: (zs; zstep).
  all: (match goal with K4 : bv_eqb (wz (ds_wrap _)) (wz 2) = _ |- _ => let K4z := fresh "K4z" in pose proof K4 as K4z; zify_cond K4z; rewrite ?unsigned_lit in K4z by lia;
          first [ assert (Ew2 : (ds_wrap X =? 2) = true) by (apply Z.eqb_eq; lia) | assert (Ew2 : (ds_wrap X =? 2) = false) by (apply Z.eqb_neq; lia) ] end).
  all: (let symaddr_p1 := constr:(symaddr (Symbols.Ubsan.s_read_buf + 0xa0)%Z) in lazymatch goal with |- evt _ _ (MS _ _ (wz symaddr_p1) _ _ _ _) => (
    assert (Ewc : ds_wrap X = 2) by (apply Z.eqb_eq; exact Ew2);
    zstep; zstep;
    call (crc32_callU HCRC (cs_adler (ds_strm X)) D lo (zb8 (arr_slice (arr_of_list inp) (cs_next_in (ds_strm X)) (rb_len X more))));
    [ rewrite zb8_length, arr_slice_length', ?Z2Nat.id by lia; first [ reflexivity | f_equal; lia | match goal with |- ?G => fail 1 "NV" G end ]
    | lia
    | apply H16; lia
    | lia
    | rewrite zb8_length, arr_slice_length'; lia
    | rewrite zb8_length, arr_slice_length'; lia
    | match goal with H : rw_cells _ _ ?a [CB _ (zb8 _)] |- bytes_at _ _ ?a _ => exact (proj1 (u8arr_of_rw_cells usegs _ _ _ _ H)) end
    | assumption
    | assumption
    | lia
    | lia
    | left; rewrite zb8_length, arr_slice_length'; lia
    | idtac ];
    rewrite ?unsigned_lit in * by lia;
    zs) | _ => idtac end).
  all: try (let K5 := fresh "K5" in if_cases K5).
  all: (let symaddr_p2 := constr:(symaddr (Symbols.Ubsan.s_read_buf + 0x84)%Z) in lazymatch goal with |- evt _ _ (MS _ _ (wz symaddr_p2) _ _ _ _) => (
    assert (Ewt : ds_wrap X = 1) by (pose proof K5 as K5z; zify_cond K5z; rewrite ?unsigned_lit in K5z by lia; lia);
    zs; zstep; zstep; zstep;
    call (adler32_callU HADL (cs_adler (ds_strm X)) D lo (zb8 (arr_slice (arr_of_list inp) (cs_next_in (ds_strm X)) (rb_len X more))));
    [ rewrite zb8_length, arr_slice_length', ?Z2Nat.id by lia; first [ reflexivity | f_equal; lia | match goal with |- ?G => fail 1 "NV" G end ]
    | lia
    | apply H16; lia
    | lia
    | rewrite zb8_length, arr_slice_length'; lia
    | rewrite zb8_length, arr_slice_length'; lia
    | match goal with H : rw_cells _ _ ?a [CB _ (zb8 _)] |- bytes_at _ _ ?a _ => exact (proj1 (u8arr_of_rw_cells usegs _ _ _ _ H)) end
    | assumption
    | assumption
    | lia
    | lia
    | left; rewrite zb8_length, arr_slice_length'; lia
    | idtac ];
    rewrite ?unsigned_lit in * by lia;
    zstep; zs) | _ => idtac end).
  all: (let symaddr_p3 := constr:(symaddr (Symbols.Ubsan.s_read_buf + 0xac)%Z) in lazymatch goal with |- evt _ _ (MS _ _ (wz symaddr_p3) _ _ _ _) => (zs; zs; zstep; let KB := fresh "KB" in if_cases KB; [ exfalso; zify_cond KB; rewrite ?unsigned_lit in KB by lia; first [ solve [ repeat match goal with H' : _ \/ _ |- _ => clear H' end; lia ] | lia ] | ]; zstep; let KC := fresh "KC" in if_cases KC; [ exfalso; zify_cond KC; rewrite ?unsigned_lit in KC by lia; first [ solve [ repeat match goal with H' : _ \/ _ |- _ => clear H' end; lia ] | lia ] | ]; zstep; let KD := fresh "KD" in if_cases KD; [ exfalso; zify_cond KD; rewrite ?unsigned_lit in KD by lia; first [ solve [ repeat match goal with H' : _ \/ _ |- _ => clear H' end; lia ] | lia ] | ]; zs; zs; step; step) | _ => idtac end).
  all: (let symaddr_p4 := constr:(symaddr (Symbols.Ubsan.s_read_buf + 0xd0)%Z) in lazymatch goal with |- evt _ _ (MS _ _ (wz symaddr_p4) _ _ _ _) => (do 8 zs) | _ => idtac end).
  all: lazymatch goal with |- evt _ _ (MS _ _ (ret_pc _) _ _ _ _) => (
    apply evt_done; unfold read_buf_win_post;
    pose proof (read_buf_eqn_any X off more (rb_len X more) eq_refl Hnpos) as Hrb;
    rewrite Hrb; cbn [fst snd]; do 15 eexists; split; [ reflexivity | ];
    split; [ exact MU3 | ]; split; [ exact WMo | ]; split; [ assumption | ]; split;
    [ match goal with FRX : rw_cells _ _ _ _, STK : stk _ _ _ _ |- _ => release_frame FRX STK (bv_unsigned sp) end; assumption | ]
    ) | _ => idtac end.
  all: lazymatch goal with |- DREP _ _ _ /\ din _ _ _ => (
    try assert (Ewt1 : (ds_wrap X =? 1) = true) by (apply Z.eqb_eq; assumption);
    try assert (Ew1 : (ds_wrap X =? 1) = false) by (apply Z.eqb_neq; intro E1w; pose proof K5 as K5z; zify_cond K5z; rewrite ?unsigned_lit in K5z by lia; lia);
    assert (Hrbv : rb_len X more = cs_avail_in (ds_strm X) \/ rb_len X more = more) by (unfold rb_len; destruct (more <? cs_avail_in (ds_strm X)); lia);
    try assert (Ew1 : (ds_wrap X =? 1) = false) by (apply Z.eqb_neq; lia);
    destruct H3 as [Htie Hrng];
    split; [ split | ]) | _ => idtac end.
  all: lazymatch goal with |- dzs ?m2 _ _ => (
    lazymatch goal with |- context[ds_strm (set_strm ?s ?c)] => change (ds_strm (set_strm s c)) with c end;
    exists q1, q2, q3, qr; rewrite rbn_cells; unfold rbn_adler; first [ rewrite Ew1; rewrite ?Ew2 | rewrite Ewt1 ]; rewrite wz_wrap64_rb;
    match goal with H : rw_cells _ m2 ?a ?cs |- rw_cells _ m2 ?a ?cs' => replace cs' with cs; [exact H|] end;
    repeat (refine (f_equal2 (@cons cell) _ _); [ first [ reflexivity | (do 2 f_equal; lia) | (do 2 f_equal; rewrite ?Htie; rewrite map_unsigned_zb8_rb by (apply slice_range_rb; [exact Hrng | lia | lia | unfold zlength; lia]); reflexivity) | (do 2 f_equal; first [rewrite Htie | match goal with |- ?G => fail 2 "EL" G end]; unfold zb8; rewrite (adler32_upd_spec (cs_adler (ds_strm X)) D); [ reflexivity | pose proof (H16 ltac:(apply Z.eqb_eq in Ewt1; lia)); lia | lia | apply slice_range_rb; [exact Hrng | lia | lia | unfold zlength; lia] ]) ] | ]); first [reflexivity | refine (f_equal2 (@cons cell) _ _); [ do 2 f_equal | reflexivity ] ]) | _ => idtac end.
  all: lazymatch goal with |- din ?m2 _ _ => (
    unfold din in H2 |- *; destruct H2 as [E2|H2]; [left; exact E2| right]; eapply bytes_at_transport; [ exact H2 | match goal with H : munch _ _ m2 |- _ => exact H end | ];
    rewrite zb8_length; cbn [disjoint_from];
    pose proof (dio_below_NI _ _ _ _ _ H9 H8f) as INf; pose proof (io_iS _ _ _ _ H9) as ISf; unfold apart in ISf;
    unfold zlength in INf, ISf; unfold apart in IW; lia) | _ => idtac end.
  all: lazymatch goal with |- DST ?m2 _ (set_strm ?s ?c) => (
    apply (DST_set_strm dsB m2 L s c (fun h => h));
    assert (Hd0 : DST m L X) by (constructor; assumption);
    pose proof (lo_sw L Hlay) as LW1; pose proof (lo_wp L Hlay) as LW2; pose proof (lo_wh L Hlay) as LW3; pose proof (lo_wb L Hlay) as LW4; unfold apart in LW1, LW2, LW3, LW4; pose proof B2 as B2'; pose proof B7 as B7'; pose proof H6 as H6';
    eapply DST_winupd; [ exact Hd0 | match goal with H : munch _ _ m2 |- _ => exact H end | match goal with H : wmono _ _ m2 |- _ => exact H end
      | cbn [disjoint_from]; rb_Ssep L Hlay | cbn [disjoint_from]; rb_Ssep L Hlay | cbn [disjoint_from]; rb_Ssep L Hlay | cbn [disjoint_from]; rb_Ssep L Hlay | | rewrite arr_len_upd; assumption ];
    rewrite av8_upd_slice by (unfold zlength; rewrite ?arr_slice_length'; lia);
    rewrite arr_slice_length';
    apply (u8arr_join3k m2 (dl_Aw L) _ _ _ (Z.to_nat off) (Z.to_nat (rb_len X more)));
    [ rewrite length_firstn, av8_length; lia
    | exact (u8arr_of_rw_cells usegs _ _ _ _ O1x)
    | rewrite Htie; replace (dl_Aw L + Z.of_nat (Z.to_nat off)) with D by lia;
      match goal with H : rw_cells _ _ _ _ |- _ => exact H end
    | exact (u8arr_of_rw_cells usegs _ _ _ _ O3x) ]) | _ => idtac end.
Qed.
End RB.

Definition rbo_strm (s : deflate_state) (l : list Z) (n : Z) : cstrm :=
  let st := cs_emit (cset_avail_in (ds_strm s) (cs_avail_in (ds_strm s) - n)) l in
  let st2 := if ds_wrap s =? 1 then cset_adler st (adler32_upd (cs_adler (ds_strm s)) l)
             else if ds_wrap s =? 2 then cset_adler st (crc32_upd (cs_adler (ds_strm s)) l) else st in
  cset_total_in (cset_next_in st2 (cs_next_in (ds_strm s) + n)) (wrap64 (cs_total_in (ds_strm s) + n)).

Lemma read_buf_eqo : forall s more n, n = rb_len s more -> 0 < n ->
  read_buf s RB_next_out more = (set_strm s (rbo_strm s (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n) n), n).
Proof.
  intros s more n En Pn. unfold read_buf, rbo_strm. unfold rb_len in En. cbv zeta. rewrite <- En.
  replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct (ds_wrap s =? 1); [reflexivity|]. destruct (ds_wrap s =? 2); reflexivity.
Qed.

Definition rbo_zs (L : dlay) (X : deflate_state) (l : list Z) (n : Z) (p1 p2 p3 : list byte) (resv : word) : list cell :=
  [C8 (wz (dl_NI L + (cs_next_in (ds_strm X) + n))); C4 (wz (cs_avail_in (ds_strm X) - n)); CB 4 p1;
   C8 (wz (wrap64 (cs_total_in (ds_strm X) + n)));
   C8 (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X))))); C4 (wz (cs_avail_out (ds_strm X))); CB 4 p2;
   C8 (wz (cs_total_out (ds_strm X)));
   C8 (wz (msg_ptr (cs_msg (ds_strm X)))); C8 (wz (dl_As L)); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0);
   C4 (wz (cs_data_type (ds_strm X))); CB 4 p3; C8 (wz (rbn_adler X l)); C8 resv].

Definition read_buf_out_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (X : deflate_state) (more : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    let n := rb_len X more in
    let l := arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_NO L, dl_NO L + Z.of_nat (length rest0))] m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ (exists p1 p2 p3 resv, rw_cells usegs m' (dl_S L) (if n =? 0 then zs_call_cells L (ds_strm X) p1 p2 p3 resv else rbo_zs L X l n p1 p2 p3 resv))
    /\ DST m' L X /\ din m' L inp
    /\ dout m' L rest0 (if n =? 0 then ds_strm X else cs_emit (ds_strm X) l).

Definition hideP_rb (P : Prop) : Prop := P.

Ltac lia_dj_rb :=
  cbn [disjoint_from]; repeat match goal with |- _ /\ _ => split end;
  try exact I;
  first [ solve [ repeat match goal with H' : _ \/ _ |- _ => clear H' end; lia ]
        | solve [ match goal with H : _ \/ _ |- _ => revert H; repeat match goal with H' : _ \/ _ |- _ => clear H' end; intro H; destruct H; lia end ]
        | lia ].

Section RBO.
Hypothesis HADL : adler32_stmt.
Hypothesis HCRC : crc32_stmtU.

Lemma read_buf_out_spec : forall (L : dlay) (X : deflate_state) (inp : list Z) (rest0 : list byte) (lo more D : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREP m L X -> din m L inp -> din_tie inp X -> dout m L rest0 (ds_strm X) -> mem_inv usegs m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_READBUF_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_below L lo (bv_unsigned sp) -> dio_sep L (zlength inp) (Z.of_nat (length rest0)) lo ->
  (Z.of_nat (length (cs_out_rev (ds_strm X))) + more <= Z.of_nat (length rest0)) -> 0 <= more < 2^31 ->
  0 <= ds_wrap X <= 2 -> (1 <= ds_wrap X -> 0 <= cs_adler (ds_strm X) < 2^64) ->
  0 <= cs_next_in (ds_strm X) -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  cs_next_in (ds_strm X) + cs_avail_in (ds_strm X) <= zlength inp ->
  0 <= cs_total_in (ds_strm X) < 2^64 ->
  D = dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X))) ->
  evt usegs (read_buf_out_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L X more inp rest0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_S L)) (wz D) (wz more) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_READ_BUF) fc None m (seg_rom usegs)).
Proof using HADL HCRC.
  intros L X inp rest0 lo more D ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m H1 H2 H3 HOUT H4 H5 H6 H7 H8 H9 HLEN H12 H15 H16 H17 H18 H19 H20 H21.
  pose proof (io_no _ _ _ _ H9) as INO. pose proof (io_io _ _ _ _ H9) as IIO. pose proof (io_os _ _ _ _ H9) as IOS. pose proof (io_ow _ _ _ _ H9) as IOW. pose proof (io_op _ _ _ _ H9) as IOP. pose proof (io_oh _ _ _ _ H9) as IOH. pose proof (io_ob _ _ _ _ H9) as IOB.
  unfold Z_READBUF_STACK in H6.
  pose proof H8 as H8f. unfold dlay_below in H8. destruct H8 as (B1 & B2 & B3 & B4 & B5 & B6 & B8img & B8hi & B7 & B8NI).
  zstep.
  carve_frame 48%nat H5.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl usegs m) as WMo.
  do 5 step.
  step.
  destruct H1 as [Hz Hd].
  pose proof (dzs_munch m m0 L [(lo, bv_unsigned sp)] (ds_strm X) Hz MU WMo ltac:(cbn [disjoint_from]; unfold dbel_S in B7; lia)) as Hz0.
  destruct Hz as (p1 & p2 & p3 & resv & Hrw).
  destruct Hz0 as (q1 & q2 & q3 & qr & Hrw0).
  unfold zs_call_cells, zs_priv_cells in Hrw0.
  pose proof (rw_cells_bound _ _ _ _ Hrw) as RB.
  destruct RB as [_ RB]. unfold zs_call_cells in RB. cbn in RB.
  (*         r4 (Z_drep r18): the stream's non-NULL fact is lo_S's, no longer `sp <= dl_S L`; posed before the NULL check *)
  pose proof (st_lay _ _ _ _ Hd) as Hlay.
  pose proof (lo_S L Hlay) as LSF. destruct LSF as (LS1 & LS2 & LS3).
  let K := fresh "K" in if_cases K; [ exfalso; zify_cond K; rewrite ?unsigned_lit in K by lia; lia | ].
  assert (Hland : Z.land (dl_S L) 7 = 0).
  { change 7 with (Z.ones 3). rewrite Z.land_ones by lia. replace (2^3) with 8 by reflexivity. exact LS2. }
  zstep.
  zstep.
  rewrite Hland.
  zstep.
  replace (if negb (bv_eqb (wz 0) (wz 0)) then wz (symaddr (Symbols.Ubsan.s_read_buf + 0xf0)%Z) else wz (symaddr (Symbols.Ubsan.s_read_buf + 0x28)%Z)) with (wz (symaddr (Symbols.Ubsan.s_read_buf + 0x28)%Z)) by reflexivity.
  zstep.
  pose proof Hrw0 as Hrw0c.
  zs.
  zstep.
  zstep.
  let K1 := fresh "K1" in if_cases K1.
  all: zstep.
  2: zstep.
  all: (let K2 := fresh "K2" in if_cases K2).
  all: (try (pose proof K1 as K1z; zify_cond K1z; rewrite ?unsigned_lit in K1z by lia)).
  all: (try (pose proof K2 as K2z; zify_cond K2z; rewrite ?unsigned_lit in K2z by lia)).
  all: (lazymatch goal with K2 : bv_eqb _ _ = true |- _ => ((try cbv_concl_iota); zstep; do 7 zs;
  assert (Hn0 : rb_len X more = 0) by (unfold rb_len; destruct (more <? cs_avail_in (ds_strm X)) eqn:E; [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]; lia);
  (try assert (Hav : cs_avail_in (ds_strm X) = 0) by lia);
  (try assert (Ew : wz more = wz 0) by (assert (Hm : more = 0) by lia; rewrite Hm; reflexivity));
  apply evt_done; unfold read_buf_out_post; cbv zeta; rewrite Hn0; cbn [Z.eqb]; (try rewrite Hav); (try rewrite Ew); do 15 eexists; split; [reflexivity|];
  split; [ apply munch_weaken with (W := [(lo, bv_unsigned sp)]); [ intros x Hx; cbn [outside] in *; intuition | exact MU ] | ];
  split; [ exact WMo | ]; split; [ exact H4 | ]; split;
  [ match goal with FRX : rw_cells _ _ _ _ |- _ => release_frame FRX H5 (bv_unsigned sp) end; assumption
  | assert (Hz : dzs m L (ds_strm X)) by (exists p1, p2, p3, resv; exact Hrw);
    pose proof (dzs_munch m m0 L [(lo, bv_unsigned sp)] (ds_strm X) Hz MU WMo ltac:(cbn [disjoint_from]; unfold dbel_S in B7; lia)) as Hz1;
    split; [ exact Hz1 | ];
    split;
    [
      eapply DST_agree; [ exact Hd | ];
      eapply ag_blocks_munch with (W := [(lo, bv_unsigned sp)]); [ exact Hlay | exact MU | exact WMo | | | | | ];
      cbn [disjoint_from]; lia
    | split; [ unfold din in H2 |- *; destruct H2 as [E2|H2]; [left; exact E2| right]; eapply bytes_at_transport; [ exact H2 | exact MU | ];
      pose proof (dio_below_NI _ _ _ _ _ H9 H8f) as IN; rewrite zb8_length; unfold zlength in IN; cbn [disjoint_from]; lia
    | unfold dout in HOUT |- *; eapply u8arr_transport; [ exact HOUT | exact MU | exact WMo | ];
      rewrite outv_length by lia; cbn [disjoint_from]; lia ] ] ]) | _ => idtac end).
  all: ((pose proof (munch_weaken [(lo, bv_unsigned sp)] [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_NO L, dl_NO L + Z.of_nat (length rest0))] m m0
          ltac:(intros x Hx; cbn [outside] in *; intuition) MU) as MU3;
        pose proof (munch_weaken [(lo, bv_unsigned sp)] [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112)] m m0
          ltac:(intros x Hx; cbn [outside] in *; intuition) MU) as MUs;
        clear MU)).
  all: ((zs; zs; step; zs; zs)).
  all: ((zs; zs; zs)).
  all: ((assert (Hmod1 : cs_avail_in (ds_strm X) <= more -> cs_avail_in (ds_strm X) mod 4294967296 = rb_len X more)
          by (intros; unfold rb_len; destruct (more <? cs_avail_in (ds_strm X)) eqn:E; [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]; rewrite Z.mod_small by lia; lia);
        assert (Hmod2 : more <= cs_avail_in (ds_strm X) -> more mod 4294967296 = rb_len X more)
          by (intros; unfold rb_len; destruct (more <? cs_avail_in (ds_strm X)) eqn:E; [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]; rewrite Z.mod_small by lia; lia);
        first [ rewrite (Hmod1 ltac:(lia)) | rewrite (Hmod2 ltac:(lia)) ]; clear Hmod1 Hmod2)).
  all: ((assert (Hnpos : 0 < rb_len X more) by (unfold rb_len; destruct (more <? cs_avail_in (ds_strm X)) eqn:E; [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]; lia);
        assert (Hnle : rb_len X more <= cs_avail_in (ds_strm X)) by (unfold rb_len; destruct (more <? cs_avail_in (ds_strm X)) eqn:E; [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]; lia);
        assert (Hnm : rb_len X more <= more) by (unfold rb_len; destruct (more <? cs_avail_in (ds_strm X)) eqn:E; [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]; lia);
        pose proof (bv_unsigned_in_range 64 sp) as Hspr; unfold bv_modulus in Hspr; cbn in Hspr;
        destruct (lo_w L Hlay) as (w1 & _ & w2 & _);
        destruct (io_ni _ _ _ _ H9) as (IN0 & _);
        pose proof (io_iw _ _ _ _ H9) as IW;
        unfold zlength in H19, IW, IIO;
        (*         r5 (Z_drep r18): as in read_buf_win_spec *)
        assert (NHl : dl_NI L + Z.of_nat (length inp) < 2^64)
          by (destruct (io_nhi _ _ _ _ H9) as [NH0|NH0]; unfold zlength in NH0; lia);
        pose proof (din_bytes m L inp (cs_next_in (ds_strm X)) (rb_len X more) H2 H17 ltac:(lia) ltac:(unfold zlength; lia)) as Hsrc0;
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
          assert (Hw1 : u8arr usegs mm (dl_NO L) (outv rest0 (ds_strm X))) by (unfold dout in HOUT; eapply u8arr_transport; [ exact HOUT | exact MUs | exact WMo | rewrite outv_length by lia; cbn [disjoint_from]; pose proof (io_oS _ _ _ _ H9) as OSx; unfold apart in OSx; lia ]) end;
        destruct (u8arr_split3 _ (dl_NO L) _ (length (cs_out_rev (ds_strm X))) (Z.to_nat (rb_len X more)) Hw1 ltac:(rewrite outv_length; lia)) as (O1 & O2 & O3); clear MUs; let T := type of Hrw0c in assert (Hbox : boxedP T) by exact Hrw0c; let T1 := type of O1 in assert (Ob1 : boxedP T1) by exact O1; let T3 := type of O3 in assert (Ob3 : boxedP T3) by exact O3)).
  all: ((call (memcpy_Zk _ _ _);
        [ eapply bytes_at_transport; [ exact Hsrc0 | exact MU3 | rewrite zb8_length, arr_slice_length'; rewrite Z2Nat.id by lia; cbn [disjoint_from];
            pose proof (dio_below_NI _ _ _ _ _ H9 H8f) as IN1; pose proof (io_iS _ _ _ _ H9) as ISx; unfold apart in ISx;
            unfold zlength in IN1, ISx; unfold apart in IIO; destruct IIO; lia ]
        | rewrite zb8_length, arr_slice_length'; reflexivity
        | replace D with (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X)))) by lia; exact O2
        | unfold apart in IIO; destruct IIO; lia
        | assumption
        | lia | lia | lia
        | idtac ])).
  all: ((match goal with H : forall A cs, boxedP (rw_cells _ _ _ _) -> _ |- _ => rename H into Hxfer end; match goal with H : forall A bs, boxedP (u8arr _ _ _ _) -> _ |- _ => rename H into Hxfu end;
        lazymatch type of Hbox with boxedP (rw_cells _ _ _ ?cs) =>
          assert (Hrw2 := Hxfer _ cs Hbox ltac:(cbn [disjoint_from cells_size csize]; unfold zlength in *; pose proof (lo_Sw L Hlay) as LSwx; pose proof (io_oS _ _ _ _ H9) as OSx; unfold apart, zlength in LSwx, OSx; lia));  pose proof Hrw2 as Hrw2c end;
        assert (O1x := Hxfu _ _ Ob1 ltac:(cbn [disjoint_from]; rewrite ?length_firstn, ?length_skipn, ?outv_length by lia; lia));
        assert (O3x := Hxfu _ _ Ob3 ltac:(cbn [disjoint_from]; rewrite ?length_firstn, ?length_skipn, ?outv_length by lia; lia));
        apply rw_cells_of_u8arr in O1x; apply rw_cells_of_u8arr in O3x;
        rewrite length_firstn, outv_length, Nat.min_l in O1x by lia; rewrite length_skipn, outv_length in O3x by lia)).
  all: ((assert (Es1 : cs_avail_in (ds_strm X) <= more -> wz (cs_avail_in (ds_strm X)) = wz (rb_len X more))
          by (intros; unfold rb_len; destruct (more <? cs_avail_in (ds_strm X)) eqn:E; [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]; f_equal; lia);
        assert (Es2 : more <= cs_avail_in (ds_strm X) -> wz more = wz (rb_len X more))
          by (intros; unfold rb_len; destruct (more <? cs_avail_in (ds_strm X)) eqn:E; [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]; f_equal; lia);
        first [ rewrite (Es1 ltac:(lia)) | rewrite (Es2 ltac:(lia)) ]; clear Es1 Es2)).
  all: ((lay_open Hlay; pose proof (lo_sw L Hlay) as LSW; pose proof (lo_Ss L Hlay) as LSs; pose proof (lo_Sw L Hlay) as LSw; unfold apart in LSW, LSs, LSw)).
  all: ((destruct Hd as [HdA HdB HdC HdD Hdlt Hddt Hdbt Hdblc Hdheap Hddep Hdwin Hdprev Hdhead Hdpend Hdlens Hdlay];
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
          pose proof (dsA_munch m mm L X _ HdA MU3 WMo ltac:(cbn [disjoint_from]; unfold apart in IOS; lia)) as HdA2 end)).
  all: ((destruct HdA2 as (hA1 & hA2 & hA3 & hA4 & hA5 & GA); unfold dsA_cells in GA)).
  all: ((destruct (lo_s L Hlay) as (As1 & As2 & _ & _);
        assert (AL2 : Z.land (dl_As L) 7 = 0) by (replace 7 with (Z.ones 3) by reflexivity; rewrite Z.land_ones by lia; change (2^3) with 8; lia);
        assert (AB2 : bv_eqb (wz (Z.land (dl_As L) 7)) (wz 0) = true) by (rewrite AL2; reflexivity))).
  (*         r5 (Z_drep r18): from here to pc 141228 the code stores into the stream; the output pieces (O1x / O3x) and
     the frame survive those stores only if provably apart from the stream: io_oS and dbel_S, open until then. *)
  all: (pose proof (io_oS _ _ _ _ H9) as OSz; unfold apart in OSz; pose proof B7 as B7z; unfold dbel_S in B7z).
  all: ((zs; zstep)).
  all: ((let K3 := fresh "K3" in if_cases K3)).
  all: (try (exfalso; zify_cond K3; rewrite ?unsigned_lit in K3 by lia; lia)).
  all: ((zstep; zstep; rewrite AB2; cbn [negb]; zs; zs; zstep)).
  all: ((let K4 := fresh "K4" in if_cases K4)).
  all: (try (exfalso; zify_cond K4; rewrite ?unsigned_lit in K4 by lia; lia)).
  all: ((zs; zstep)).
  all: (assert (IOPK : hideP_rb (apart (dl_NI L) (zlength inp) (dl_NO L) (Z.of_nat (length rest0)) /\ apart (dl_NO L) (Z.of_nat (length rest0)) (dl_As L) DS_SIZE /\ apart (dl_NO L) (Z.of_nat (length rest0)) (dl_Aw L) DS_WIN /\ apart (dl_NO L) (Z.of_nat (length rest0)) (dl_Ap L) (2 * DS_NPREV) /\ apart (dl_NO L) (Z.of_nat (length rest0)) (dl_Ah L) (2 * DS_NHEAD) /\ apart (dl_NO L) (Z.of_nat (length rest0)) (dl_Ab L) DS_PEND)) by (exact (conj (io_io _ _ _ _ H9) (conj (io_os _ _ _ _ H9) (conj (io_ow _ _ _ _ H9) (conj (io_op _ _ _ _ H9) (conj (io_oh _ _ _ _ H9) (io_ob _ _ _ _ H9))))))); clear IIO IOS IOW IOP IOH IOB).
  all: ((match goal with K4 : bv_eqb (wz (ds_wrap _)) (wz 2) = _ |- _ => let K4z := fresh "K4z" in pose proof K4 as K4z; zify_cond K4z; rewrite ?unsigned_lit in K4z by lia;
          first [ assert (Ew2 : (ds_wrap X =? 2) = true) by (apply Z.eqb_eq; lia) | assert (Ew2 : (ds_wrap X =? 2) = false) by (apply Z.eqb_neq; lia) ] end)).
  all: ((let symaddr_p5 := constr:(symaddr (Symbols.Ubsan.s_read_buf + 0xa0)%Z) in lazymatch goal with |- evt _ _ (MS _ _ (wz symaddr_p5) _ _ _ _) => (
    assert (Ewc : ds_wrap X = 2) by (apply Z.eqb_eq; exact Ew2);
    zstep; zstep;
    call (crc32_callU HCRC (cs_adler (ds_strm X)) D lo (zb8 (arr_slice (arr_of_list inp) (cs_next_in (ds_strm X)) (rb_len X more))));
    [ rewrite zb8_length, arr_slice_length', ?Z2Nat.id by lia; first [ reflexivity | f_equal; lia | match goal with |- ?G => fail 1 "NV" G end ]
    | lia
    | apply H16; lia
    | lia
    | rewrite zb8_length, arr_slice_length'; lia
    | rewrite zb8_length, arr_slice_length'; lia
    | match goal with H : rw_cells _ _ ?a [CB _ (zb8 _)] |- bytes_at _ _ ?a _ => exact (proj1 (u8arr_of_rw_cells usegs _ _ _ _ H)) end
    | assumption
    | assumption
    | lia
    | lia
    | left; rewrite zb8_length, arr_slice_length'; lia
    | idtac ];
    rewrite ?unsigned_lit in * by lia;
    zs) | _ => idtac end)).
  all: (try (let K5 := fresh "K5" in if_cases K5)).
  all: ((let symaddr_p6 := constr:(symaddr (Symbols.Ubsan.s_read_buf + 0x84)%Z) in lazymatch goal with |- evt _ _ (MS _ _ (wz symaddr_p6) _ _ _ _) => (
    assert (Ewt : ds_wrap X = 1) by (pose proof K5 as K5z; zify_cond K5z; rewrite ?unsigned_lit in K5z by lia; lia);
    zs; zstep; zstep; zstep;
    call (adler32_callU HADL (cs_adler (ds_strm X)) D lo (zb8 (arr_slice (arr_of_list inp) (cs_next_in (ds_strm X)) (rb_len X more))));
    [ rewrite zb8_length, arr_slice_length', ?Z2Nat.id by lia; first [ reflexivity | f_equal; lia | match goal with |- ?G => fail 1 "NV" G end ]
    | lia
    | apply H16; lia
    | lia
    | rewrite zb8_length, arr_slice_length'; lia
    | rewrite zb8_length, arr_slice_length'; lia
    | match goal with H : rw_cells _ _ ?a [CB _ (zb8 _)] |- bytes_at _ _ ?a _ => exact (proj1 (u8arr_of_rw_cells usegs _ _ _ _ H)) end
    | assumption
    | assumption
    | lia
    | lia
    | left; rewrite zb8_length, arr_slice_length'; lia
    | idtac ];
    rewrite ?unsigned_lit in * by lia;
    zstep; zs) | _ => idtac end)).
  (*         r5 (Z_drep r18): IOPK (output vs input / blocks, six disjunctions) is opened after the last stream stores
     below, so their store checks' lia calls stay small. *)
  all: ((let symaddr_p7 := constr:(symaddr (Symbols.Ubsan.s_read_buf + 0xac)%Z) in lazymatch goal with |- evt _ _ (MS _ _ (wz symaddr_p7) _ _ _ _) => (zs; zs; zstep; let KB := fresh "KB" in if_cases KB; [ exfalso; zify_cond KB; rewrite ?unsigned_lit in KB by lia; first [ solve [ repeat match goal with H' : _ \/ _ |- _ => clear H' end; lia ] | lia ] | ]; zstep; let KC := fresh "KC" in if_cases KC; [ exfalso; zify_cond KC; rewrite ?unsigned_lit in KC by lia; first [ solve [ repeat match goal with H' : _ \/ _ |- _ => clear H' end; lia ] | lia ] | ]; zstep; let KD := fresh "KD" in if_cases KD; [ exfalso; zify_cond KD; rewrite ?unsigned_lit in KD by lia; first [ solve [ repeat match goal with H' : _ \/ _ |- _ => clear H' end; lia ] | lia ] | ]; zs; zs; step; step) | _ => idtac end)).
  all: ((let symaddr_p8 := constr:(symaddr (Symbols.Ubsan.s_read_buf + 0xd0)%Z) in lazymatch goal with |- evt _ _ (MS _ _ (wz symaddr_p8) _ _ _ _) => (do 8 zs) | _ => idtac end)).
  all: (try clear OSz; try clear B7z).
  all: (lazymatch goal with |- evt _ _ (MS _ _ (ret_pc _) _ _ _ _) => (
    apply evt_done; unfold read_buf_out_post; cbv zeta;
    replace (rb_len X more =? 0) with false by (symmetry; apply Z.eqb_neq; lia); do 15 eexists; split; [ reflexivity | ];
    split; [ exact MU3 | ]; split; [ exact WMo | ]; split; [ assumption | ]; split;
    [ match goal with FRX : rw_cells _ _ _ _, STK : stk _ _ _ _ |- _ => release_frame FRX STK (bv_unsigned sp) end; assumption | ]
    ) | _ => idtac end).
  all: (lazymatch goal with |- (exists _ _ _ _, rw_cells _ _ _ _) /\ _ => (
    try assert (Ewt1 : (ds_wrap X =? 1) = true) by (apply Z.eqb_eq; assumption);
    try assert (Ew1 : (ds_wrap X =? 1) = false) by (apply Z.eqb_neq; lia);
    try assert (Ew1 : (ds_wrap X =? 1) = false) by (apply Z.eqb_neq; intro E1w; pose proof K5 as K5z; zify_cond K5z; rewrite ?unsigned_lit in K5z by lia; lia);
    assert (Hrbv : rb_len X more = cs_avail_in (ds_strm X) \/ rb_len X more = more) by (unfold rb_len; destruct (more <? cs_avail_in (ds_strm X)); lia);
    destruct H3 as [Htie Hrng];
    split; [ | split; [ | split ] ]) | _ => idtac end).
  all: (unfold hideP_rb in IOPK; destruct IOPK as (IIO & IOS & IOW & IOP & IOH & IOB); unfold apart in IIO, IOS, IOW, IOP, IOH, IOB).
  all: (lazymatch goal with |- exists _ _ _ _, rw_cells _ ?m2 _ _ => (
    clear IIO IOS IOW IOP IOH IOB;
    exists q1, q2, q3, qr; unfold rbo_zs; unfold rbn_adler; first [ rewrite Ew1; rewrite ?Ew2 | rewrite Ewt1 ]; rewrite ?wz_wrap64_rb;
    match goal with H : rw_cells _ m2 ?a ?cs |- rw_cells _ m2 ?a ?cs' => replace cs' with cs; [exact H|] end;
    repeat (refine (f_equal2 (@cons cell) _ _); [ first [ reflexivity | (do 2 f_equal; lia) | (do 2 f_equal; rewrite ?Htie; rewrite map_unsigned_zb8_rb by (apply slice_range_rb; [exact Hrng | lia | lia | unfold zlength; lia]); reflexivity) | (do 2 f_equal; rewrite Htie; unfold zb8; rewrite (adler32_upd_spec (cs_adler (ds_strm X)) D); [ reflexivity | pose proof (H16 ltac:(apply Z.eqb_eq in Ewt1; lia)); lia | lia | apply slice_range_rb; [exact Hrng | lia | lia | unfold zlength; lia] ]) ] | ]); first [reflexivity | refine (f_equal2 (@cons cell) _ _); [ do 2 f_equal | reflexivity ] ]) | _ => idtac end).
  all: (lazymatch goal with |- DST ?m2 _ _ => (
    assert (Hd0 : DST m L X) by (constructor; assumption);
    eapply DST_agree; [ exact Hd0 | ];
    eapply ag_blocks_munch; [ exact Hlay | match goal with H : munch _ _ m2 |- _ => exact H end | match goal with H : wmono _ _ m2 |- _ => exact H end | | | | | ];
    rb_blk L Hlay) | _ => idtac end).
  all: (lazymatch goal with |- din ?m2 _ _ => (
    unfold din in H2 |- *; destruct H2 as [E2|H2]; [left; exact E2| right]; eapply bytes_at_transport; [ exact H2 | match goal with H : munch _ _ m2 |- _ => exact H end | ];
    rewrite zb8_length; cbn [disjoint_from]; try clear IOS; try clear IOW; try clear IOP; try clear IOH; try clear IOB;
    pose proof (dio_below_NI _ _ _ _ _ H9 H8f) as INd; unfold zlength in INd; pose proof (io_iS _ _ _ _ H9) as ISd; unfold apart, zlength in ISd; revert INd ISd;
    pose proof (io_io _ _ _ _ H9) as IIOd; unfold apart, zlength in IIOd; revert IIOd;
    repeat match goal with H' : _ \/ _ |- _ => clear H' end; intros IIOd INd ISd;
    repeat match goal with |- _ /\ _ => split end; try exact I;
    first [ (left; lia) | (right; lia) | (destruct IIOd; [left; lia | right; lia]) | (destruct IIOd; [right; lia | left; lia]) | lia
          | match goal with |- ?G => match goal with MH : munch ?W _ _ |- _ => fail 3 "DIN" G "W=" W end end ]) | _ => idtac end).
  all: (lazymatch goal with |- dout ?m2 _ _ _ => (
    repeat match goal with H' : _ \/ _ |- _ => clear H' end;
    replace (rb_len X more =? 0) with false by (symmetry; apply Z.eqb_neq; lia);
    unfold dout; rewrite outv_emit by (rewrite arr_slice_length'; lia);
    rewrite arr_slice_length';
    apply (u8arr_join3k m2 (dl_NO L) _ _ _ (length (cs_out_rev (ds_strm X))) (Z.to_nat (rb_len X more)));
    [ rewrite length_firstn, outv_length; lia
    | exact (u8arr_of_rw_cells usegs _ _ _ _ O1x)
    | rewrite Htie; replace (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X)))) with D by lia;
      match goal with H : rw_cells _ _ _ _ |- _ => exact H end
    | exact (u8arr_of_rw_cells usegs _ _ _ _ O3x) ]) | _ => idtac end).
  all: match goal with |- ?G => fail 0 "REMAINING" G end.
Qed.
End RBO.
