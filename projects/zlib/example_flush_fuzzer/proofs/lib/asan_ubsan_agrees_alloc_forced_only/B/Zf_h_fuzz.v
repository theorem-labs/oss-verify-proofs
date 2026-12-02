(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio ZApi ZHarness ZInst ZApiF ZHarnessF ZHarnessFok ZApiOkF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_iface D_defs D_kit D_libiface D_clx L_libA I_lift I_lkit X_atexit
  Zlib_iface Z_cboundA Zh_kit Zf_needs Zf_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(* ---------- pure and static helpers ---------- *)

(* the size test at 0x85600: bltu (n - 1048577), -1048573 *)
Lemma size_testF : forall n, 0 <= n < 67108864 ->
  ((n + -1048577) mod 18446744073709551616 < 18446744073708503043 <-> (n < 4 \/ 1048576 < n)).
Proof.
  intros n Hn. destruct (Z_lt_le_dec n 1048577) as [H|H].
  - replace (n + -1048577) with ((n + 18446744073708503039) + (-1) * 18446744073709551616) by lia.
    rewrite Z_mod_plus_full, Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

Definition seg_rw_byteF (SEGS : list Segment) (z : Z) : bool :=
  match find_segment SEGS z 1 with
  | Some s => (seg_writable s && seg_readable s &&
               match segment_byte_at (seg_bytes s) (Z.to_N (z - Z.of_N (seg_base s))) with Some _ => true | None => false end)%bool
  | None => false
  end.
Fixpoint seg_rw_goF (SEGS : list Segment) (a : Z) (fuel : nat) : bool :=
  match fuel with O => true | S f => (seg_rw_byteF SEGS a && seg_rw_goF SEGS (a + 1) f)%bool end.
Definition seg_rw_okF (SEGS : list Segment) (a n : Z) : bool :=
  (Z.leb 0 a && Z.leb 0 n && Z.leb (a + n) (2 ^ 64) && seg_rw_goF SEGS a (Z.to_nat n))%bool.

Lemma seg_rw_goF_sound : forall SEGS f a, seg_rw_goF SEGS a f = true -> forall i, 0 <= i < Z.of_nat f -> seg_rw_byteF SEGS (a + i) = true.
Proof.
  induction f as [|f IH]; intros a H i Hi; [lia|]. cbn [seg_rw_goF] in H. apply andb_prop in H as [H1 H2].
  destruct (Z.eq_dec i 0) as [->|Hne]; [rewrite Z.add_0_r; exact H1|].
  replace (a + i) with ((a + 1) + (i - 1)) by lia. apply (IH _ H2). lia.
Qed.

Lemma seg_rw_byteF_sound : forall (m : mem) z, 0 <= z < 2 ^ 64 -> seg_rw_byteF bsegs z = true ->
  wview bsegs m (wa z) <> None /\ exists b, mrd bsegs m (wa z) = Some b.
Proof.
  intros m z Hz H. unfold seg_rw_byteF in H.
  destruct (find_segment bsegs z 1) as [s|] eqn:F; [|discriminate].
  apply andb_prop in H as [H Hb]. apply andb_prop in H as [Hw Hr].
  destruct (segment_byte_at (seg_bytes s) (Z.to_N (z - Z.of_N (seg_base s)))) as [bb|] eqn:Hby; [|discriminate].
  assert (Hu : bv_unsigned (wa z) = z) by (apply wa_unsigned; exact Hz).
  assert (WV : wview bsegs m (wa z) <> None).
  { unfold wview. destruct (m (wa z)) as [b0|]; [discriminate|].
    match goal with |- context [find_segment bsegs ?x 1] => assert (Ex : x = z) by exact Hu; rewrite Ex end.
    rewrite F, Hw, Hby. discriminate. }
  split; [exact WV| exact (wview_mrd_A m _ WV)].
Qed.

Lemma seg_rw_okF_sound : forall a n, seg_rw_okF bsegs a n = true -> forall m : mem, wr_at bsegs m a n /\ stk bsegs m a (a + n).
Proof.
  intros a n H m. unfold seg_rw_okF in H.
  apply andb_prop in H as [H Hall]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. apply Z.leb_le in H3.
  assert (G : forall i, 0 <= i < n -> wview bsegs m (wa (a + i)) <> None /\ exists b, mrd bsegs m (wa (a + i)) = Some b).
  { intros i Hi. apply seg_rw_byteF_sound; [lia|]. apply (seg_rw_goF_sound _ _ _ Hall). lia. }
  split.
  - split; [lia|]. split; [lia|]. intros i Hi. exact (proj1 (G i Hi)).
  - split; [lia|]. split; [lia|]. intros x Hx. replace x with (a + (x - a)) by lia. apply G. lia.
Qed.

Lemma seg_rw_dataF : seg_rw_okF bsegs ZHF_DATA_A 8 = true. Proof. vm_compute. reflexivity. Qed.
Lemma seg_rw_datalenF : seg_rw_okF bsegs ZHF_DATALEN_A 8 = true. Proof. vm_compute. reflexivity. Qed.
Lemma zhf_cell_rw : forall a (m : mem), seg_rw_okF bsegs a 8 = true -> exists v, rw_cells bsegs m a [C8 v].
Proof.
  intros a m H. destruct (seg_rw_okF_sound a 8 H m) as [W S].
  destruct (stk_bytes bsegs m a (a + 8) S ltac:(lia)) as (bs & Hl & Hb).
  replace (a + 8 - a) with 8 in Hl by lia. change (Z.to_nat 8) with 8%nat in Hl.
  destruct (le8_of_bytes bs Hl) as (z & _ & Hz).
  exists (wz z). split; [| exact W].
  split; [cbn; tauto|]. cbn [cells_bytes cbytes]. rewrite app_nil_r. rewrite Hz. exact Hb.
Qed.

Lemma outside_app_lF : forall W1 W2 x, outside (W1 ++ W2) x -> outside W1 x.
Proof. induction W1 as [|[lo hi] W1 IH]; intros W2 x H; [exact I|]. cbn [app outside] in *. split; [exact (proj1 H)| exact (IH _ _ (proj2 H))]. Qed.
Lemma outside_app_rF : forall W1 W2 x, outside (W1 ++ W2) x -> outside W2 x.
Proof. induction W1 as [|[lo hi] W1 IH]; intros W2 x H; [exact H|]. cbn [app outside] in H. exact (IH _ _ (proj2 H)). Qed.

Lemma to_bytes_unsignedF : forall bs : list byte, to_bytes (map bv_unsigned bs) = bs.
Proof.
  intros bs. unfold to_bytes. rewrite map_map. rewrite <- (map_id bs) at 2. apply map_ext. intros b. apply bv_eq.
  rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.
Lemma to_bytes_zerosF : forall k, to_bytes (zrepeat 0 k) = repeat z8 (Z.to_nat k).
Proof. intros k. unfold to_bytes, zrepeat. apply map_repeat. Qed.
Lemma unsigned_bytesF : forall bs : list byte, Forall (fun c => 0 <= c < 256) (map bv_unsigned bs).
Proof.
  intros bs. apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as (b & <- & _).
  pose proof (bv_unsigned_in_range 8 b) as R. change (bv_modulus 8) with 256 in R. exact R.
Qed.
Lemma norm8_idF : forall l, Forall (fun c => 0 <= c < 256) l -> norm8 l = l.
Proof.
  intros l H. unfold norm8. rewrite <- (map_id l) at 2. apply map_ext_in. intros x Hx.
  rewrite Forall_forall in H. apply Z.mod_small. exact (H x Hx).
Qed.

Lemma live_remove_consF : forall p e l, live_remove p (e :: l) = if fst e =? p then live_remove p l else e :: live_remove p l.
Proof. intros p e l. unfold live_remove. cbn. destruct (fst e =? p); cbn; reflexivity. Qed.
Lemma live_remove_idF : forall p l, (forall q k, In (q, k) l -> q <> p) -> live_remove p l = l.
Proof.
  induction l as [|[q k] l IH]; intros H; [reflexivity|]. rewrite live_remove_consF. cbn [fst].
  destruct (Z.eqb_spec q p) as [E|E]; [exfalso; exact (H q k (or_introl eq_refl) E)|]. f_equal. apply IH. intros q' k' Hin. apply (H q' k'). right. exact Hin.
Qed.
Lemma live_remove_midF : forall p n l1 l2, (forall q k, In (q, k) (l1 ++ l2) -> q <> p) -> live_remove p (l1 ++ (p, n) :: l2) = l1 ++ l2.
Proof.
  induction l1 as [|[q k] l1 IH]; intros l2 H.
  - cbn [app] in *. rewrite live_remove_consF. cbn [fst]. rewrite Z.eqb_refl. apply live_remove_idF. exact H.
  - cbn [app] in *. rewrite live_remove_consF. cbn [fst]. destruct (Z.eqb_spec q p) as [E|E]; [exfalso; exact (H q k (or_introl eq_refl) E)|].
    f_equal. apply IH. intros q' k' Hin. apply (H q' k'). right. exact Hin.
Qed.

(* the credit budget: the two callocs, test_flush and test_sync fit in FUZZ_COST *)
Lemma costs_roomF : forall cl n, 0 <= cl <= 4194404 -> 0 <= n <= 1048576 ->
  0 <= mcost cl /\ 0 <= mcost n /\ mcost cl + mcost n + ZHF_TF_COST + ZHF_TS_COST <= FUZZ_COST /\ 0 <= ZHF_TF_COST /\ 0 <= ZHF_TS_COST.
Proof.
  intros cl n Hc Hn.
  let v := eval vm_compute in ZHF_TF_COST in change ZHF_TF_COST with v.
  let v := eval vm_compute in ZHF_TS_COST in change ZHF_TS_COST with v.
  let v := eval vm_compute in FUZZ_COST in change FUZZ_COST with v.
  unfold mcost. destruct (cl <=? 64512); destruct (n <=? 64512); lia.
Qed.

(* LIB_A reads only the five library tables, all inside LIB_FP and none of them the two statics *)
Lemma LIB_A_statF : forall m m', LIB_A m ->
  agree_on (fun x => in_ranges LIB_FP x /\ ~ (ZHF_DATA_A <= x < ZHF_DATA_A + 8) /\ ~ (ZHF_DATALEN_A <= x < ZHF_DATALEN_A + 8)) m m' -> LIB_A m'.
Proof.
  intros m m' H AG. unfold LIB_A, ZHF_DATA_A, ZHF_DATALEN_A in *. rewrite Forall_forall in *. intros p Hp. specialize (H p Hp).
  apply (ro_cells_agree bsegs m m' _ _ H). intros x Hx. apply AG.
  unfold LIB_RO_CELLS in Hp. cbn [In] in Hp. unfold LIB_FP.
  destruct Hp as [Hp|[Hp|[Hp|[Hp|[Hp|[]]]]]]; subst p; cbn [fst snd] in Hx.
  - change (Z.of_nat (cells_size LIBC_configuration_table)) with 160 in Hx. split; [exists 0xbe260, 0xbe300; split; [left; reflexivity| lia]| lia].
  - change (Z.of_nat (cells_size LIBC_z_errmsg)) with 80 in Hx. split; [exists 0xbe320, 0xbe370; split; [right; left; reflexivity| lia]| lia].
  - change (Z.of_nat (cells_size LIBC_static_l_desc)) with 32 in Hx. split; [exists 0xbe3a0, 0xbe3c0; split; [do 2 right; left; reflexivity| lia]| lia].
  - change (Z.of_nat (cells_size LIBC_static_d_desc)) with 32 in Hx. split; [exists 0xbe3e0, 0xbe400; split; [do 3 right; left; reflexivity| lia]| lia].
  - change (Z.of_nat (cells_size LIBC_static_bl_desc)) with 32 in Hx. split; [exists 0xbe420, 0xbe440; split; [do 4 right; left; reflexivity| lia]| lia].
Qed.

(* ---------- the walks of LLVMFuzzerTestOneInput (0x855c0 .. 0x85680, flush's 1.4 both image) ---------- *)

(* the 48-byte frame: 8 unused bytes, comprLen, s2, s1, s0, ra *)
Definition fzf_frame (m : mem) (usp : Z) (j0 : list byte) (c8 c2 c1 c0 ra : word) : Prop :=
  rw_cells bsegs m (usp + -48) [CB 8 j0; C8 c8; C8 c2; C8 c1; C8 c0; C8 ra].

(* S0: 0x855c0 .. 0x855e0, the prologue up to the call of compressBound *)
Lemma fzf_w0 : forall (usp lo n : Z) (dw ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 48 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (j0 j8 : list byte),
      ms = entry_st (wz 0x855e4) (wz (usp + -48)) gp tp t0 t1 t2 (wz n) dw (wz n) (wz n) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_compressBound m1
      /\ munch [(usp - 48, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -48)
      /\ rw_cells bsegs m1 (usp + -48) [CB 8 j0; CB 8 j8; C8 s2; C8 s1; C8 s0; C8 ra])
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 dw (wz n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc e_fuzz m).
Proof.
  intros until m. intros ST LO LOS SPH MI.
  unfold entry_st, e_fuzz, e_compressBound in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 48, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 48%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 48 _ [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 5 lstep.
  xsteps_to 0xa7490%Z.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(* S1 + S2: 0x855e4 .. 0x85618, after compressBound (a0 = bd) to the skip (0x85668) or to calloc (1, comprLen) *)
Lemma fzf_w1 : forall (usp n bd : Z) (dw gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (j0 j8 : list byte) (c2 c1 c0 cra v1 v2 : word) F fc (m : mem),
  0 <= bd < 2^64 -> 0 <= n < 67108864 -> 0x7fff7f800000 <= usp - 48 -> usp < 2^63 ->
  rw_cells bsegs m (usp + -48) [CB 8 j0; CB 8 j8; C8 c2; C8 c1; C8 c0; C8 cra] ->
  rw_cells bsegs m ZHF_DATA_A [C8 v1] -> rw_cells bsegs m ZHF_DATALEN_A [C8 v2] -> mem_inv bsegs m ->
  evt bsegs (fun ms =>
      ((n < 4 \/ 1048576 < n) /\ exists (m' : mem) (b0 b1 b2 : word),
         ms = MS (mkR (wz 0x855e4) (wz (usp + -48)) gp tp t0 t1 t2 (wz n) dw b0 b1 b2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (wz 0x85668) fc None m' (seg_rom bsegs)
         /\ munch [(usp - 48, usp); (0x5f9cc0, 0x5f9cc8); (0x5f9ce0, 0x5f9ce8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
         /\ fzf_frame m' usp j0 (wz (bd ≪ 1 + 100)) c2 c1 c0 cra)
      \/ (4 <= n <= 1048576 /\ exists (m' : mem) (b2 : word),
         ms = entry_st (wz 0x8561c) (wz (usp + -48)) gp tp t0 t1 t2 (wz n) dw (wz 1) (wz (bd ≪ 1 + 100)) b2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc RT_iface.e_calloc m'
         /\ munch [(usp - 48, usp); (0x5f9cc0, 0x5f9cc8); (0x5f9ce0, 0x5f9ce8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
         /\ fzf_frame m' usp j0 (wz (bd ≪ 1 + 100)) c2 c1 c0 cra
         /\ rw_cells bsegs m' ZHF_DATA_A [C8 dw] /\ rw_cells bsegs m' ZHF_DATALEN_A [C8 (wz n)]))
    (MS (mkR (wz 0x855e4) (wz (usp + -48)) gp tp t0 t1 t2 (wz n) dw (wz bd) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (wz 0x855e4)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros BD N0 LOS SPH FR DA DL MI.
  unfold fzf_frame, entry_st, RT_iface.e_calloc, ZHF_DATA_A, ZHF_DATALEN_A in *.
  destruct (size_testF n N0) as [SZ1 SZ2].
  pose proof (munch_refl [(usp - 48, usp); (0x5f9cc0, 0x5f9cc8); (0x5f9ce0, 0x5f9ce8)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x855e4)) with (wz 0x855e4) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EU : bv_unsigned (wz (usp + -48)) = usp + -48) by (apply unsigned_lit; lia).
  zhide.
  do 7 lstep.
  lstep.
  if_cases K; zify_cond K.
  - apply evt_done. left. split; [exact (SZ1 K)|]. do 4 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption| exact FR].
  - assert (INR : 4 <= n <= 1048576).
    { destruct (Z_lt_le_dec n 4) as [X|X]; [pose proof (SZ2 (or_introl X)); lia|].
      destruct (Z_lt_le_dec 1048576 n) as [Y|Y]; [pose proof (SZ2 (or_intror Y)); lia| lia]. }
    xsteps_to 0x56b78%Z.
    apply evt_done. right. split; [exact INR|]. do 2 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FR|]. split; [exact DA| exact DL].
Qed.

(* S3: 0x8561c .. 0x85628, after calloc #1 (a0 = C): mv s2,a0 (no test since #16543), to the call of calloc #2 *)
Lemma fzf_w3 : forall (sp n C : Z) (gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  0 < C < 2^64 ->
  evt bsegs (fun ms => ms = entry_st (wz 0x8562c) (wz sp) gp tp t0 t1 t2 (wz n) s1 (wz 1) (wz n) a2 a3 a4 a5 a6 a7
                             (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc RT_iface.e_calloc m)
    (MS (mkR (wz 0x8561c) (wz sp) gp tp t0 t1 t2 (wz n) s1 (wz C) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (wz 0x8561c)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HC. unfold entry_st, RT_iface.e_calloc.
  replace (ret_pc (wz 0x8561c)) with (wz 0x8561c) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  zhide.
  xsteps_to 0x56b78%Z.
  apply evt_done. reflexivity.
Qed.

(* S4: 0x8562c .. 0x85640, after calloc #2 (a0 = U): mv s1,a0, the two tests of #16543 (beqz s2, beqz s1), a0 = s2 = compr, to the call of test_flush *)
Lemma fzf_w4 : forall (sp n C U : Z) (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  0 < C < 2^64 -> 0 < U < 2^64 -> 0 <= sp -> sp + 8 < 2^63 ->
  evt bsegs (fun ms => ms = entry_st (wz 0x85644) (wz sp) gp tp t0 t1 t2 (wz n) (wz U) (wz C) (wz (sp + 8)) a2 a3 a4 a5 a6 a7
                             (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_test_flush m)
    (MS (mkR (wz 0x8562c) (wz sp) gp tp t0 t1 t2 (wz n) s1 (wz U) a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (wz 0x8562c)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HC HU SP0 SP1. unfold entry_st, e_test_flush.
  replace (ret_pc (wz 0x8562c)) with (wz 0x8562c) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  zhide.
  zstep.
  zstep. if_cases K; zify_cond K; [exfalso; rewrite ?unsigned_lit in K by lia; lia|].
  zstep. if_cases K2; zify_cond K2; [exfalso; rewrite ?unsigned_lit in K2 by lia; lia|].
  xsteps_to 0x84c74%Z.
  apply evt_done. reflexivity.
Qed.

(* S5: 0x85644 .. 0x85654, after test_flush to the call of test_sync *)
Lemma fzf_w5 : forall (sp n C U clen : Z) (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  0 <= sp -> sp + 16 < 2^63 -> rw_cells bsegs m (sp + 8) [C8 (wz clen)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => ms = entry_st (wz 0x85658) (wz sp) gp tp t0 t1 t2 (wz n) (wz U) (wz C) (wz clen) (wz U) (wz n) a4 a5 a6 a7
                             (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_test_sync m)
    (MS (mkR (wz 0x85644) (wz sp) gp tp t0 t1 t2 (wz n) (wz U) a0 a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (wz 0x85644)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros SP0 SP1 CELL MI. unfold entry_st, e_test_sync.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x85644)) with (wz 0x85644) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  zhide.
  lstep.
  xsteps_to 0x85138%Z.
  apply evt_done. reflexivity.
Qed.

(* S6: 0x85658 .. 0x8565c, after test_sync to free (compr) *)
Lemma fzf_w6 : forall (sp n C U : Z) (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  evt bsegs (fun ms => ms = entry_st (wz 0x85660) (wz sp) gp tp t0 t1 t2 (wz n) (wz U) (wz C) a1 a2 a3 a4 a5 a6 a7
                             (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc RT_iface.e_free m)
    (MS (mkR (wz 0x85658) (wz sp) gp tp t0 t1 t2 (wz n) (wz U) a0 a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (wz 0x85658)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. unfold entry_st, RT_iface.e_free.
  replace (ret_pc (wz 0x85658)) with (wz 0x85658) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  xsteps_to 0x56b70%Z.
  apply evt_done. reflexivity.
Qed.

(* S7: 0x85660 .. 0x85664, after free (compr) to free (uncompr) *)
Lemma fzf_w7 : forall (sp n C U : Z) (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  evt bsegs (fun ms => ms = entry_st (wz 0x85668) (wz sp) gp tp t0 t1 t2 (wz n) (wz U) (wz U) a1 a2 a3 a4 a5 a6 a7
                             (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc RT_iface.e_free m)
    (MS (mkR (wz 0x85660) (wz sp) gp tp t0 t1 t2 (wz n) (wz U) a0 a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (wz 0x85660)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. unfold entry_st, RT_iface.e_free.
  replace (ret_pc (wz 0x85660)) with (wz 0x85660) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  xsteps_to 0x56b70%Z.
  apply evt_done. reflexivity.
Qed.

(* S8: 0x85668 .. 0x85680, the epilogue (shared by the skip path) *)
Lemma fzf_w8 : forall (usp lo : Z) (x1 gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (j0 : list byte) (c8 c2 c1 c0 ra : word) F fc (m : mem),
  stk bsegs m lo (usp + -48) -> lo <= usp - 48 -> 0x7fff7f800000 <= lo -> usp < 2^63 ->
  fzf_frame m usp j0 c8 c2 c1 c0 ra -> mem_inv bsegs m ->
  evt bsegs (fun ms => ms = MS (mkR ra (wz usp) gp tp t0 t1 t2 c0 c1 (wz 0) a1 a2 a3 a4 a5 a6 a7 c2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom bsegs)
                       /\ stk bsegs m lo usp)
    (MS (mkR x1 (wz (usp + -48)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x85668) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros ST LO LOS SPH FR MI. unfold fzf_frame in FR.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz (usp + -48)) = usp + -48) by (apply unsigned_lit; lia).
  pose proof (stk_release bsegs m lo (usp + -48) _ ST FR ltac:(lia)) as ST2.
  cbn [cells_size csize Nat.add] in ST2. replace (usp + -48 + Z.of_nat 48) with usp in ST2 by lia.
  zhide.
  do 7 lstep.
  apply evt_done. split; [reflexivity| exact ST2].
Qed.

Lemma site_traces_syncF :
  In [ZA_IINIT_RA; ZHF_FZ_TS_RA] SITE_TRACES /\ In [ZA_UPDW_RA; ZHF_TS_INFL1_RA; ZHF_FZ_TS_RA] SITE_TRACES
  /\ In [ZA_UPDW_RA; ZHF_TS_INFL2_RA; ZHF_FZ_TS_RA] SITE_TRACES.
Proof.
  unfold SITE_TRACES.
  repeat split; apply in_or_app; right; cbn [In]; repeat (first [left; reflexivity | right]).
Qed.

(* ---------- the composition: the section of A/Zf_closed r13 (66432532), the A shape, until B/Zf_closed is frozen;
   then its section, verbatim ---------- *)
Section Closed.
Variable za : zapiF.
Hypothesis HMSG : forall payload, harness_msg payload = harness_msgsF za payload.
Hypothesis HEXIT : forall payload, harness_exit payload = None.
Hypothesis HCLEN : zf_clen_ok za.
Hypothesis ZOK : zapiF_ok za.
Hypothesis HZB : forall n, ZF_MIN <= n <= ZF_MAX -> zf_bound za n = z_bound the_zapi n.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Hypothesis RC : rt_contracts RT.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis NEEDS : zf_needs RT OUT_rep ERR_rep IO_FP.

Hypothesis TFL : rtest_flush_cpsA za RT OUT_rep ERR_rep IO_FP.
Hypothesis TSY : rtest_sync_cpsA za RT OUT_rep ERR_rep IO_FP.

Local Ltac ul := cbv beta; unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, FUZZ_STACK, ZHF_TEST_STACK, ZA_STACK, ZF_MIN, ZF_MAX, ZHF_DATA_A, ZHF_DATALEN_A in *; lia.

(* carry a stack cell list H across a call whose preservation fact is PR, by the transport lemma STK *)
Local Ltac stkp STK PR H H' :=
  lazymatch type of H with
  | rw_cells _ ?mi ?a ?cs => pose proof (STK _ mi _ a cs PR ltac:(lia) ltac:(cbn [cells_size csize Nat.add]; lia) H) as H'
  end.

Lemma NLIBF : forall x, outside LIB_FP x -> ~ (ZHF_DATA_A <= x < ZHF_DATA_A + 8) /\ ~ (ZHF_DATALEN_A <= x < ZHF_DATALEN_A + 8).
Proof.
  intros x OL. pose proof (not_in_ranges_of_outside _ _ OL) as NL. unfold ZHF_DATA_A, ZHF_DATALEN_A.
  split; intros Hin; apply NL; [exists 0x5f9ce0, 0x5f9ce8| exists 0x5f9cc0, 0x5f9cc8];
    (split; [unfold LIB_FP; first [do 5 right; left; reflexivity| do 6 right; left; reflexivity]| lia]).
Qed.

Theorem fuzz_one_exit_F : forall (XE : mem -> Prop) (XE_FP : list (Z * Z)),
  xe_ok IO_FP XE XE_FP -> ckexit_contract RT OUT_rep ERR_rep XE -> fuzz_one_exit RT OUT_rep ERR_rep LIB_A XE XE_FP.
Proof using HEXIT.
  intros XE XE_FP _ _. unfold fuzz_one_exit. intros. exfalso.
  match goal with H : harness_exit _ = Some _ |- _ => rewrite HEXIT in H; discriminate H end.
Qed.

Theorem fuzz_one_ret_F : fuzz_one_ret RT OUT_rep ERR_rep IO_FP LIB_A.
Proof using za HMSG HEXIT HCLEN ZOK HZB RT OUT_rep ERR_rep IO_FP RC AF_DRV OUT_loc ERR_loc IO_img NEEDS TFL TSY.
  pose proof (rc_facts RT RC) as AF.
  pose proof site_traces_syncF as (TR1 & TR2 & TR3).
  pose proof (zfn_calloc RT OUT_rep ERR_rep IO_FP NEEDS) as CALLOC. unfold calloc_zhf_contract in CALLOC.
  intros Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m d bs lo
    HXN FD2 A0 A1 TP RA D0 NB BD INL FRS LPOS LMAX CRED S0C LIB0 ERR0 SSP0 ART0 MI0 ST0 LOW LOR SPT SPA SP0 T c Hc Hk.
  subst a0 a1. rewrite HMSG.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof (PMfd_mat_stable F0 fs0) as MST.
  set (usp := bv_unsigned sp) in *. set (n := Z.of_nat (length bs)) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (NR : 0 <= n < 67108864) by (unfold n; change (2^26) with 67108864 in NB; lia).
  assert (LO1 : 0x7fff7f800000 <= lo) by ul.
  assert (LO2 : lo + 0x40000 <= usp) by ul.
  assert (USP1 : usp < 2^63) by ul.
  assert (LR0 : forall p k, In (p, k) (rt_live RT Σ) -> 0 < p /\ p + k <= lo /\ (p + k <= 0x10000 \/ SEGTOP_A <= p)).
  { intros p k Hin. destruct (af_live_range RT AF Σ m p k ART0 Hin) as (R0 & R1 & R2). split; [exact R0|]. split; [lia| exact R2]. }
  (* an initial client cell is never in the entry's stack window *)
  assert (NFR : forall x, aclient (rt_live RT Σ) [] usp x -> ~ (lo <= x < usp)).
  { intros x Ha. destruct Ha as [H|[H|[(p & k & Hin & H)|[(f & k & [] & _)|(f & k & [] & _)]]]]; [lia| pose proof (client_static_range x H); ul|].
    destruct (LR0 p k Hin) as (_ & A1 & _). lia. }
  assert (IOS : forall x, in_ranges IO_FP x -> client_static x /\ ~ (ZHF_DATA_A <= x < ZHF_DATA_A + 8) /\ ~ (ZHF_DATALEN_A <= x < ZHF_DATALEN_A + 8)).
  { intros x Hx. destruct (IO_img x Hx) as (CS & _ & OL). split; [exact CS| exact (NLIBF x OL)]. }
  (* the end of both paths *)
  set (KF := fun x => aclient (rt_live RT Σ) [] usp x /\ ~ (ZHF_DATA_A <= x < ZHF_DATA_A + 8) /\ ~ (ZHF_DATALEN_A <= x < ZHF_DATALEN_A + 8) /\ outside IO_FP x).
  assert (FIN : forall c' (Σ' : rts RT) (leaked : list (Z * Z)) (Pm : machine_state -> Prop) (m' : mem),
            ASTA RT Σ' (PMfd F0 fs0) Pm c' ->
            (forall ms, Pm ms -> ret_st ra (wz usp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 0) m' ms) ->
            ART RT Σ' m' -> mem_inv bsegs m' -> stk bsegs m' lo usp ->
            agree_on KF m m' -> ERR_rep m' -> (forall so, OUT_rep so m -> OUT_rep so m') ->
            rt_live RT Σ' = leaked ++ rt_live RT Σ -> leak_ok leaked -> rt_frames RT Σ' = [] -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
            rt_credit RT Σ - FUZZ_COST <= rt_credit RT Σ' ->
            rz bsegs c' T).
  { intros c' Σ' leaked Pm m' Hc' RSP ART' MI' ST' AG' ERR' OUT' LV' LK' FRS' SP' CR'.
    apply Hk. exists Σ', leaked. split; [| split; [exact LV'|]; split; [exact LK'|]; split; [exact FRS'|]; split; [exact SP'| exact CR']].
    apply (ASTA_conseq RT Σ' _ _ _ c' Hc'). intros ms HPm. exists m'. pose proof (RSP ms HPm) as RS. rewrite <- ESP in RS.
    split; [exact RS|]. split; [split; [exact ART'|]; split; [exact MI'| exact ST']|].
    split.
    { intros a Ha Ho. apply AG'. rewrite FRS in Ha. split; [exact Ha|].
      pose proof (NLIBF _ (outside_app_lF _ _ _ Ho)) as (N1 & N2). split; [exact N1|]. split; [exact N2|].
      exact (outside_app_rF _ _ _ Ho). }
    split.
    { apply (LIB_A_statF m m' LIB0). eapply agree_sub; [exact AG'|]. intros x (HL & N1 & N2).
      split; [right; left; exact (proj1 (LIB_img x HL))|]. split; [exact N1|]. split; [exact N2|].
      apply outside_of_not_in_ranges'. intros HIO. destruct (IO_img x HIO) as (_ & _ & OL). exact (not_in_ranges_of_outside _ _ OL HL). }
    split; [exact ERR'| exact OUT']. }
  (* S0: the prologue *)
  rewrite ESP in Hc.
  pose proof (fzf_w0 usp lo n (wz d) ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                ST0 ltac:(lia) LO1 USP1 MI0) as W.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & j0 & j8 & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1'). clear Hc1 Hc.
  pose proof (compressBound_proofA (wz 0x855e4) (wz (usp + -48)) gp tp t0 t1 t2 (wz n) (wz d) (wz n) (wz n) a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 n ltac:(change (2^30) with 1073741824; lia) eq_refl MI1) as W.
  to_cps RT AF W c1 Hc1' Σ MST. intros c2 Hc2.
  destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & -> & BVAL) & Hc2').
  clear Hc2 Hc1'.
  (* S1 + S2: comprLen, the size test, the two statics *)
  destruct (zhf_cell_rw ZHF_DATA_A m1 seg_rw_dataF) as (v1 & DA1). destruct (zhf_cell_rw ZHF_DATALEN_A m1 seg_rw_datalenF) as (v2 & DL1).
  pose proof (bv_unsigned_in_range 64 a0') as BR. change (bv_modulus 64) with (2^64) in BR.
  assert (EA0 : a0' = wz (bv_unsigned a0')) by (symmetry; apply Z_to_bv_bv_unsigned).
  set (bd := bv_unsigned a0') in *. rewrite EA0 in Hc2'.
  pose proof (fzf_w1 usp n bd (wz d) gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
                j0 j8 s2 s1 s0 ra v1 v2 F fc m1 BR NR ltac:(lia) USP1 FR1 DA1 DL1 MI1) as W.
  to_cps RT AF W c2 Hc2' Σ MST. intros c3 Hc3.
  destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & CASE & Hc3'). clear Hc3 Hc2'.
  (* what the entry's own stores (the frame, the two statics) keep *)
  assert (PRE3 : forall m3, munch [(usp - 48, usp); (0x5f9cc0, 0x5f9cc8); (0x5f9ce0, 0x5f9ce8)] m1 m3 -> wmono bsegs m1 m3 ->
            agree_on KF m m3 /\ ERR_rep m3 /\ (forall so, OUT_rep so m -> OUT_rep so m3) /\ ART RT Σ m3 /\ stk bsegs m3 lo (usp + -48)).
  { intros m3 MU3 WM3.
    assert (AG3 : agree_on (fun x => outside [(usp - 48, usp); (0x5f9cc0, 0x5f9cc8); (0x5f9ce0, 0x5f9ce8)] x) m m3).
    { apply (agree_trans _ m m1 m3).
      - apply (agree_of_munch _ _ _ _ MU1). intros x (X1 & _). cbn [outside]. split; [exact X1| exact I].
      - apply (agree_of_munch _ _ _ _ MU3). intros x Hx. exact Hx. }
    assert (STA3 : forall a : word, in_ranges IO_FP (bv_unsigned a) -> m3 a = m a).
    { intros a Ha. apply AG3. destruct (IOS _ Ha) as (CS & N1 & N2). pose proof (client_static_range _ CS). cbn [outside]. ul. }
    split; [eapply agree_sub; [exact AG3|]; intros x (HA & N1 & N2 & _); pose proof (NFR x HA); cbn [outside]; ul|].
    split; [exact (ERR_loc m m3 ERR0 STA3)|]. split; [intros so HO; exact (OUT_loc so m m3 HO STA3)|].
    split.
    - apply (af_frame RT AF Σ m m3 (usp - 48) ART0 ltac:(ul)); [| exact (wmono_trans bsegs _ _ _ WM1 WM3)]. intros a Ha. apply AG3. cbn [outside].
      split; [intros X; apply Ha; left; ul|]. split; [intros X; apply Ha; right; left; apply client_static_intro; lia|].
      split; [intros X; apply Ha; right; left; apply client_static_intro; lia| exact I].
    - apply (stk_agree_nw bsegs m1 m3 _ _ ST1). apply (agree_of_munch _ _ _ _ MU3). intros x Hx. cbn [outside]. ul. }
  destruct CASE as [(OOR & m3 & b0 & b1 & b2 & -> & MU3 & WM3 & MI3 & FR3)|(INR & m3 & b2 & -> & MU3 & WM3 & MI3 & FR3 & DA3 & DL3)].
  - (* the skip path: size <= 3 or size > 1 MiB *)
    destruct (PRE3 m3 MU3 WM3) as (AG3 & ERR3 & OUT3 & ART3 & ST3).
    pose proof (fzf_w8 usp lo (wz 0x855e4) gp tp t0' t1' t2' (wz n) (wz d) b0 b1 b2 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
                  j0 (wz (bd ≪ 1 + 100)) s2 s1 s0 ra F fc m3 ST3 ltac:(lia) LO1 USP1 FR3 MI3) as W.
    to_cps RT AF W c3 Hc3' Σ MST. intros c4 Hc4.
    assert (EM : harness_msgsF za (map bv_unsigned bs) = []).
    { unfold harness_msgsF, zlength. rewrite length_map. fold n.
      replace ((n <? ZF_MIN) || (ZF_MAX <? n))%bool with true; [reflexivity|]. symmetry. apply orb_true_iff. unfold ZF_MIN, ZF_MAX.
      destruct OOR; [left; apply Z.ltb_lt; lia| right; apply Z.ltb_lt; lia]. }
    rewrite EM. change (evw 2 []) with (@nil event).
    assert (R : rz bsegs c4 T).
    2:{ eapply rz_conseq'; [exact R|]. apply t_eq_sym, t_emit_nil_eq. eapply rz_nonempty. exact R. }
    apply (FIN c4 Σ [] _ m3 Hc4).
    + intros ms (-> & _). unfold ret_st. do 16 eexists. reflexivity.
    + exact ART3.
    + exact MI3.
    + destruct (ASTA_unpack RT Σ _ _ c4 Hc4) as (ms4 & (_ & ST4) & _). exact ST4.
    + exact AG3.
    + exact ERR3.
    + exact OUT3.
    + reflexivity.
    + split; [unfold FUZZ_LEAK; cbn; lia| intros p k []].
    + exact FRS.
    + reflexivity.
    + unfold FUZZ_COST. change (2 ^ 34) with 17179869184. lia.
  - (* the in-range path: 4 <= size <= 1 MiB *)
    destruct (PRE3 m3 MU3 WM3) as (AG3 & ERR3 & OUT3 & ART3 & ST3).
    assert (ESP' : bv_unsigned (wz (usp + -48)) = usp + -48) by (apply unsigned_lit; ul).
    (* the model side: comprLen, test_flush's result, the two messages *)
    set (dl := map bv_unsigned bs).
    assert (DLEN : zlength dl = n) by (unfold dl, zlength; rewrite length_map; reflexivity).
    assert (DLB : Forall (fun b => 0 <= b < 256) dl) by exact (unsigned_bytesF bs).
    pose proof (zfo_bound za ZOK n ltac:(ul)) as ZB. unfold ZBF_MAX, ZF_MAX in ZB.
    set (cl := CLENF za n).
    assert (CLR : 104 <= cl <= 4194404) by (unfold cl, CLENF; lia).
    assert (EBD : bd = zf_bound za n).
    { unfold bd. rewrite (BVAL ltac:(unfold ZH_MAX; lia)), <- (HZB n ltac:(ul)). apply unsigned_lit. lia. }
    assert (ECL : bd ≪ 1 + 100 = cl) by (rewrite EBD, Z.shiftl_mul_pow2 by lia; unfold cl, CLENF; change (2 ^ 1) with 2; lia).
    rewrite ECL in Hc3', FR3.
    destruct (test_flush_pure za dl cl) as [[msg1 clen] buf] eqn:ETF.
    pose proof (HCLEN dl ltac:(rewrite DLEN; ul) DLB) as HC. cbv zeta in HC. rewrite DLEN in HC. fold cl in HC. rewrite ETF in HC.
    destruct HC as (CL2 & BUFL & BUFB).
    assert (EMSG : harness_msgsF za dl = msg1 ++ test_sync_pure za buf clen n).
    { unfold harness_msgsF. rewrite DLEN.
      replace ((n <? ZF_MIN) || (ZF_MAX <? n))%bool with false by (symmetry; apply orb_false_iff; split; apply Z.ltb_ge; ul).
      rewrite (norm8_idF dl DLB). fold cl. rewrite ETF. reflexivity. }
    rewrite EMSG, evw_app.
    eapply rz_conseq'; [| apply t_eq_sym, t_emit_app].
    set (T1 := t_emit (evw 2 (test_sync_pure za buf clen n)) T).
    pose proof (costs_roomF cl n ltac:(lia) ltac:(lia)) as (MC1 & MC2 & MCS & TF0 & TS0).
    (* the frame, in three parts: 8 unused bytes, the comprLen cell P, the saved registers *)
    unfold fzf_frame in FR3.
    apply (rw_cells_app m3 (usp + -48) [CB 8 j0] _) in FR3 as [FA3 FR3]. cbn [cells_size csize Nat.add] in FR3.
    apply (rw_cells_app m3 _ [C8 (wz cl)] _) in FR3 as [FP3 FB3]. cbn [cells_size csize Nat.add] in FB3.
    replace (usp + -48 + Z.of_nat 8) with (usp + -40) in FP3, FB3 by lia.
    replace (usp + -40 + Z.of_nat 8) with (usp + -32) in FB3 by lia.
    (* transport kit for the calls *)
    assert (KFC : forall live' x, (forall e, In e (rt_live RT Σ) -> In e live') -> KF x -> aclient live' [] (usp + -48) x).
    { intros live' x HL (HA & _). apply (aclient_mono (rt_live RT Σ) [] usp live' [] (usp + -48) x HA HL); [intros e []| lia]. }
    assert (IOC : forall live' x, in_ranges IO_FP x -> aclient live' [] (usp + -48) x).
    { intros live' x Hx. right; left. exact (proj1 (IOS x Hx)). }
    assert (STEP_P : forall live' mi mj, (forall e, In e (rt_live RT Σ) -> In e live') -> rt_pres live' [] (usp + -48) mi mj ->
              agree_on KF m mi -> ERR_rep mi -> (forall so, OUT_rep so m -> OUT_rep so mi) ->
              agree_on KF m mj /\ ERR_rep mj /\ (forall so, OUT_rep so m -> OUT_rep so mj)).
    { intros live' mi mj HL PR AGi ERRi OUTi.
      assert (STA : forall a : word, in_ranges IO_FP (bv_unsigned a) -> mj a = mi a) by (intros a Ha; apply PR; exact (IOC live' _ Ha)).
      split; [apply (agree_trans _ m mi mj AGi); exact (agree_of_pres _ _ _ _ _ _ PR (fun x Hx => KFC live' x HL Hx))|].
      split; [exact (ERR_loc mi mj ERRi STA)|]. intros so HO. exact (OUT_loc so mi mj (OUTi so HO) STA). }
    assert (STK_P : forall live' mi mj a cs, rt_pres live' [] (usp + -48) mi mj -> usp + -48 <= a -> a + Z.of_nat (cells_size cs) <= usp ->
              rw_cells bsegs mi a cs -> rw_cells bsegs mj a cs).
    { intros live' mi mj a cs PR A1 A2 HC. apply (rw_cells_agree_nw bsegs _ _ _ _ HC). apply (agree_of_pres _ _ _ _ _ _ PR). intros x Hx. left. ul. }
    assert (STAT_P : forall live' mi mj a (v : word), rt_pres live' [] (usp + -48) mi mj -> (a = ZHF_DATA_A \/ a = ZHF_DATALEN_A) ->
              rw_cells bsegs mi a [C8 v] -> rw_cells bsegs mj a [C8 v]).
    { intros live' mi mj a v PR A1 HC. apply (rw_cells_agree_nw bsegs _ _ _ _ HC). apply (agree_of_pres _ _ _ _ _ _ PR). intros x Hx.
      cbn [cells_size csize Nat.add] in Hx. right; left. apply client_static_intro. ul. }
    assert (COK : forall (Σx : rts RT) (mx : mem), stk bsegs mx lo (usp + -48) -> rt_sp0 RT Σx = rt_sp0 RT Σ -> call_ok RT Σx mx (wz (usp + -48)) lo).
    { intros Σx mx A1 A2. unfold call_ok. rewrite ESP', A2. split; [exact A1|]. split; [exact LOW|]. split; [ul|]. split; [ul|].
      clear - SPA. Z.div_mod_to_equations. lia. }
    assert (UNW : forall r, In r ZHF_ALLOC_RAS -> 0 <= r < 2^64 -> zhf_unwind_ok (wz r) (wz n) (wz (usp + -48))).
    { intros r Hr Rr. split; [rewrite unsigned_lit by lia; exact Hr|]. left. rewrite ESP', unsigned_lit by lia. ul. }
    (* calloc (1, comprLen) -> C *)
    pose proof (CALLOC Σ (PMfd F0 fs0) (wz 0x8561c) (wz (usp + -48)) gp tp t0' t1' t2' (wz n) (wz d) (wz 1) (wz cl) b2 a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc m3 1 cl lo (PMfd_fdfs_only _ _) MST
                  ltac:(change (2^32) with 4294967296; lia) ltac:(change (2^32) with 4294967296; lia) ltac:(lia) eq_refl eq_refl TP
                  ltac:(unfold FUZZ_LIVE in LMAX; lia) ltac:(rewrite Z.mul_1_l; lia)
                  ART3 MI3 (COK Σ m3 ST3 eq_refl) (UNW 0x8561c ltac:(left; reflexivity) ltac:(lia))) as CC.
    apply (cps_realizes bsegs _ _ _ c3 CC Hc3'). clear CC.
    intros c4 (Σ1 & C & Hc4 & LV1 & FRS1 & SP1 & CR1 & C0 & C16 & CTOP).
    destruct (ASTA_unpack RT Σ1 _ _ c4 Hc4) as (ms4 & (m4 & RS4 & (ART4 & MI4 & WM4 & ST4) & PR4 & _ & _ & BZ4) & Hc4'). clear Hc4 Hc3'.
    destruct RS4 as (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F4 & fc4 & ->).
    rewrite ESP' in ST4, PR4. rewrite FRS in PR4. rewrite FRS in FRS1. rewrite Z.mul_1_l in LV1, CR1, CTOP, BZ4.
    destruct (STEP_P (rt_live RT Σ) m3 m4 (fun e He => He) PR4 AG3 ERR3 OUT3) as (AG4 & ERR4 & OUT4).
    stkp STK_P PR4 FA3 FA4. stkp STK_P PR4 FP3 FP4. stkp STK_P PR4 FB3 FB4.
    pose proof (STAT_P _ m3 m4 _ _ PR4 (or_introl eq_refl) DA3) as DA4.
    pose proof (STAT_P _ m3 m4 _ _ PR4 (or_intror eq_refl) DL3) as DL4.
    assert (INC1 : In (C, cl) (rt_live RT Σ1)) by (rewrite LV1; left; reflexivity).
    destruct (af_live_range RT AF Σ1 m4 C cl ART4 INC1) as (_ & CHI & CSEG). rewrite SP1 in CHI.
    assert (CDJ : forall p k, In (p, k) (rt_live RT Σ) -> C + cl <= p \/ p + k <= C).
    { intros p k Hin. exact (af_live_disj RT AF Σ1 m4 C cl p k [] (rt_live RT Σ) ART4 LV1 Hin). }
    (* S3, then calloc (1, size) -> U *)
    pose proof (fzf_w3 (usp + -48) n C gp tp w0 w1 w2 (wz d) e1 e2 e3 e4 e5 e6 e7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6 F4 fc4 m4 ltac:(ul)) as W.
    to_cps RT AF W c4 Hc4' Σ1 MST. intros c5 Hc5.
    destruct (ASTA_unpack RT Σ1 _ _ c5 Hc5) as (ms5 & -> & Hc5'). clear Hc5 Hc4'.
    pose proof (CALLOC Σ1 (PMfd F0 fs0) (wz 0x8562c) (wz (usp + -48)) gp tp w0 w1 w2 (wz n) (wz d) (wz 1) (wz n) e2 e3 e4 e5 e6 e7
                  (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6 F4 fc4 m4 1 n lo (PMfd_fdfs_only _ _) MST
                  ltac:(change (2^32) with 4294967296; lia) ltac:(change (2^32) with 4294967296; lia) ltac:(lia) eq_refl eq_refl TP
                  ltac:(rewrite LV1; cbn [length]; unfold FUZZ_LIVE in LMAX; lia) ltac:(rewrite Z.mul_1_l, CR1; lia)
                  ART4 MI4 (COK Σ1 m4 ST4 SP1) (UNW 0x8562c ltac:(right; left; reflexivity) ltac:(lia))) as CC.
    apply (cps_realizes bsegs _ _ _ c5 CC Hc5'). clear CC.
    intros c6 (Σ2 & U & Hc6 & LV2 & FRS2 & SP2 & CR2 & U0 & U16 & UTOP).
    destruct (ASTA_unpack RT Σ2 _ _ c6 Hc6) as (ms6 & (m5 & RS5 & (ART5 & MI5 & WM5 & ST5) & PR5 & _ & _ & BZ5) & Hc6'). clear Hc6 Hc5'.
    destruct RS5 as (x0 & x1 & x2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & x3 & x4 & x5 & x6 & F5 & fc5 & ->).
    rewrite ESP' in ST5, PR5. rewrite FRS1 in PR5, FRS2. rewrite Z.mul_1_l in LV2, CR2, UTOP, BZ5. rewrite LV1 in LV2. rewrite SP1 in SP2.
    assert (HL1 : forall e, In e (rt_live RT Σ) -> In e (rt_live RT Σ1)) by (intros e He; rewrite LV1; right; exact He).
    destruct (STEP_P (rt_live RT Σ1) m4 m5 HL1 PR5 AG4 ERR4 OUT4) as (AG5 & ERR5 & OUT5).
    stkp STK_P PR5 FA4 FA5. stkp STK_P PR5 FP4 FP5. stkp STK_P PR5 FB4 FB5.
    pose proof (STAT_P _ m4 m5 _ _ PR5 (or_introl eq_refl) DA4) as DA5.
    pose proof (STAT_P _ m4 m5 _ _ PR5 (or_intror eq_refl) DL4) as DL5.
    assert (BC5 : bytes_at bsegs m5 C (repeat z8 (Z.to_nat cl))).
    { apply (bytes_at_agree bsegs m4 m5 _ _ BZ4). apply (agree_of_pres _ _ _ _ _ _ PR5). intros x Hx. rewrite repeat_length in Hx.
      right; right; left. exists C, cl. split; [exact INC1| lia]. }
    assert (INU2 : In (U, n) (rt_live RT Σ2)) by (rewrite LV2; left; reflexivity).
    assert (INC2 : In (C, cl) (rt_live RT Σ2)) by (rewrite LV2; right; left; reflexivity).
    destruct (af_live_range RT AF Σ2 m5 U n ART5 INU2) as (_ & UHI & USEG). rewrite SP2 in UHI.
    assert (UDJ : forall p k, In (p, k) ((C, cl) :: rt_live RT Σ) -> U + n <= p \/ p + k <= U).
    { intros p k Hin. exact (af_live_disj RT AF Σ2 m5 U n p k [] ((C, cl) :: rt_live RT Σ) ART5 LV2 Hin). }
    pose proof (UDJ C cl (or_introl eq_refl)) as UC.
    (* what an agreement with the initial memory on KF gives: the payload, the stack-guard cell, LIB_A *)
    destruct INL as [(pd & kd & INd & PD1 & PD2)|EB]; [| exfalso; assert (n = 0) by (unfold n; rewrite EB; reflexivity); lia].
    assert (DATA_K : forall mi, agree_on KF m mi -> bytes_at bsegs mi d bs).
    { intros mi AGi. apply (bytes_at_agree bsegs m mi _ _ BD). eapply agree_sub; [exact AGi|]. intros x Hx. fold n in Hx.
      destruct (LR0 pd kd INd) as (A0 & A1 & A2).
      split; [right; right; left; exists pd, kd; split; [exact INd| lia]|].
      split; [ul|]. split; [ul|].
      apply outside_of_not_in_ranges'. intros HIO. pose proof (client_static_range x (proj1 (IOS x HIO))). ul. }
    assert (SSP_K : forall (Σx : rts RT) mi, ART RT Σx mi -> agree_on KF m mi -> io_ssp mi).
    { intros Σx mi HA AGi. destruct SSP0 as (g & _ & G). exists g. split; [exact (proj2 (af_got_lib RT AF Σx mi HA))|].
      apply (ro_cells_agree bsegs m mi _ _ G). eapply agree_sub; [exact AGi|]. intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      assert (CS : client_static x) by (apply client_static_intro; lia).
      split; [right; left; exact CS|]. split; [ul|]. split; [ul|].
      apply outside_of_not_in_ranges'. intros HIO. apply (proj1 (proj2 (IO_img x HIO))). unfold drv_cell, SSP_GUARD. right; left. lia. }
    assert (LIB_K : forall mi, agree_on KF m mi -> LIB_A mi).
    { intros mi AGi. apply (LIB_A_statF m mi LIB0). eapply agree_sub; [exact AGi|]. intros x (HL & N1 & N2).
      split; [right; left; exact (proj1 (LIB_img x HL))|]. split; [exact N1|]. split; [exact N2|].
      apply outside_of_not_in_ranges'. intros HIO. destruct (IO_img x HIO) as (_ & _ & OL). exact (not_in_ranges_of_outside _ _ OL HL). }
    assert (ENV_K : forall (Σx : rts RT) mx, ART RT Σx mx -> mem_inv bsegs mx -> stk bsegs mx lo (usp + -48) -> rt_sp0 RT Σx = rt_sp0 RT Σ ->
              rt_frames RT Σx = [] -> agree_on KF m mx -> zhf_env RT Σx mx (wz (usp + -48)) lo).
    { intros Σx mx HA HM HS HP HF AGx. unfold zhf_env. rewrite ESP', HP. split; [exact HA|]. split; [exact HM|]. split; [exact HS|].
      split; [exact LOW|]. split; [ul|]. split; [ul|]. split; [clear - SPA; Z.div_mod_to_equations; lia|]. split; [ul|].
      split; [exact HF| exact (SSP_K Σx mx HA AGx)]. }
    (* S4, then test_flush (compr, &comprLen) *)
    pose proof (fzf_w4 (usp + -48) n C U gp tp x0 x1 x2 g1 g2 g3 g4 g5 g6 g7 (wz d) s3 s4 s5 s6 s7 s8 s9 s10 s11 x3 x4 x5 x6 F5 fc5 m5
                  ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul)) as W.
    to_cps RT AF W c6 Hc6' Σ2 MST. intros c7 Hc7.
    destruct (ASTA_unpack RT Σ2 _ _ c7 Hc7) as (ms7 & -> & Hc7'). clear Hc7 Hc6'.
    replace (usp + -48 + 8) with (usp + -40) in Hc7' by lia.
    assert (CD_DISJ : C + cl <= d \/ d + n <= C) by (destruct (CDJ pd kd INd); lia).
    assert (PC_DISJ : usp + -40 + 8 <= C \/ C + cl <= usp + -40) by (right; ul).
    assert (LIVE5 : Z.of_nat (length (rt_live RT Σ2)) + 5 <= LIVE_MAX) by (rewrite LV2; cbn [length]; unfold FUZZ_LIVE in LMAX; lia).
    assert (CRED5 : ZHF_TF_COST <= rt_credit RT Σ2) by (rewrite CR2, CR1; lia).
    assert (INCH5 : exists p k, In (p, k) (rt_live RT Σ2) /\ p <= d /\ d + n <= p + k)
      by (exists pd, kd; split; [rewrite LV2; right; right; exact INd| split; [exact PD1| exact PD2]]).
    pose proof (TFL Σ2 F0 fs0 (wz 0x85644) (wz (usp + -48)) gp tp x0 x1 x2 (wz n) (wz U) (wz C) (wz (usp + -40)) g2 g3 g4 g5 g6 g7
                  (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 x3 x4 x5 x6 F5 fc5 m5 C (usp + -40) d n cl dl lo
                  FD2 eq_refl eq_refl TP ltac:(ul) DLEN DLB eq_refl (conj DA5 DL5)
                  ltac:(unfold dl; rewrite to_bytes_unsignedF; exact (DATA_K m5 AG5)) D0
                  INCH5
                  ltac:(rewrite to_bytes_zerosF; exact BC5) C0 INC2
                  ltac:(rewrite ESP'; lia) FP5 (fun Σx mx H => proj1 (AF_DRV Σx mx H))
                  CD_DISJ PC_DISJ ERR5 (ENV_K Σ2 m5 ART5 MI5 ST5 SP2 FRS2 AG5) (LIB_K m5 AG5) LIVE5 CRED5) as CT.
    rewrite ETF in CT.
    apply (CT T1 c7 Hc7'). clear CT.
    intros c8 (Σ3 & lk1 & v8 & Hc8 & LV3 & LK1 & LKP1 & FRS3 & SP3 & CR3).
    destruct (ASTA_unpack RT Σ3 _ _ c8 Hc8) as (ms8 & (m6 & RS6 & (ART6 & MI6 & ST6) & PR6 & BUF6 & FP6 & ERR6 & OUT6') & Hc8'). clear Hc8 Hc7'.
    destruct RS6 as (y0 & y1 & y2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & y3 & y4 & y5 & y6 & F6 & fc6 & ->).
    rewrite ESP' in ST6, PR6. rewrite FRS2 in PR6. rewrite SP2 in SP3.
    (* transport kit for the two harness calls (footprint W ++ IO_FP) *)
    assert (KF_CH : forall q k x, q + k <= lo -> (q + k <= 0x10000 \/ SEGTOP_A <= q) ->
              (forall p k', In (p, k') (rt_live RT Σ) -> q + k <= p \/ p + k' <= q) -> KF x -> ~ (q <= x < q + k)).
    { intros q k x Q1 Q2 Q3 (HA & _) X.
      destruct HA as [H|[H|[(p & k' & Hin & H)|[(f & k' & [] & _)|(f & k' & [] & _)]]]]; [ul| pose proof (client_static_range x H); ul|].
      destruct (Q3 p k' Hin); lia. }
    assert (STEP_FP : forall live' W mi mj, (forall e, In e (rt_live RT Σ) -> In e live') -> rt_pres_fp live' [] (usp + -48) (W ++ IO_FP) mi mj ->
              (forall x, KF x -> outside W x) -> agree_on KF m mi -> agree_on KF m mj).
    { intros live' W mi mj HL PR HW AGi. apply (agree_trans _ m mi mj AGi). apply (agree_of_pres_fp _ _ _ _ _ _ _ PR).
      intros x Hx. split; [exact (KFC live' x HL Hx)|]. apply outside_app_alib; [exact (HW x Hx)| exact (proj2 (proj2 (proj2 Hx)))]. }
    assert (STK_FP : forall live' W mi mj a cs, rt_pres_fp live' [] (usp + -48) (W ++ IO_FP) mi mj -> usp + -48 <= a -> a + Z.of_nat (cells_size cs) <= usp ->
              (forall x, a <= x < a + Z.of_nat (cells_size cs) -> outside W x) -> rw_cells bsegs mi a cs -> rw_cells bsegs mj a cs).
    { intros live' W mi mj a cs PR A1 A2 HW HC. apply (rw_cells_agree_nw bsegs _ _ _ _ HC). apply (agree_of_pres_fp _ _ _ _ _ _ _ PR).
      intros x Hx. split; [left; ul|]. apply outside_app_alib; [exact (HW x Hx)|].
      apply outside_of_not_in_ranges'. intros HIO. pose proof (client_static_range x (proj1 (IOS x HIO))). ul. }
    assert (HL2 : forall e, In e (rt_live RT Σ) -> In e (rt_live RT Σ2)) by (intros e He; rewrite LV2; right; right; exact He).
    assert (AG6 : agree_on KF m m6).
    { apply (STEP_FP (rt_live RT Σ2) _ m5 m6 HL2 PR6); [| exact AG5]. intros x Hx. cbn [outside].
      split; [exact (KF_CH C cl x ltac:(ul) CSEG CDJ Hx)|]. split; [| exact I]. pose proof (NFR x (proj1 Hx)). ul. }
    pose proof (fun so HO => OUT6' so (OUT5 so HO)) as OUT6.
    assert (FA6 : rw_cells bsegs m6 (usp + -48) [CB 8 j0]).
    { apply (STK_FP _ _ m5 m6 _ _ PR6); [lia| cbn [cells_size csize Nat.add]; lia| | exact FA5].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside]. ul. }
    assert (FB6 : rw_cells bsegs m6 (usp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (STK_FP _ _ m5 m6 _ _ PR6); [lia| cbn [cells_size csize Nat.add]; lia| | exact FB5].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside]. ul. }
    assert (BU6 : bytes_at bsegs m6 U (repeat z8 (Z.to_nat n))).
    { apply (bytes_at_agree bsegs m5 m6 _ _ BZ5). apply (agree_of_pres_fp _ _ _ _ _ _ _ PR6). intros x Hx. rewrite repeat_length in Hx.
      split; [right; right; left; exists U, n; split; [exact INU2| lia]|]. apply outside_app_alib.
      - cbn [outside]. split; [lia|]. split; [ul| exact I].
      - apply outside_of_not_in_ranges'. intros HIO. pose proof (client_static_range x (proj1 (IOS x HIO))). ul. }
    (* S5, then test_sync (compr, comprLen, uncompr, size) *)
    pose proof (fzf_w5 (usp + -48) n C U clen gp tp y0 y1 y2 v8 h1 h2 h3 h4 h5 h6 h7 s3 s4 s5 s6 s7 s8 s9 s10 s11 y3 y4 y5 y6 F6 fc6 m6
                  ltac:(ul) ltac:(ul) ltac:(replace (usp + -48 + 8) with (usp + -40) by lia; exact FP6) MI6) as W.
    to_cps RT AF W c8 Hc8' Σ3 MST. intros c9 Hc9.
    destruct (ASTA_unpack RT Σ3 _ _ c9 Hc9) as (ms9 & -> & Hc9'). clear Hc9 Hc8'.
    assert (INC3 : In (C, cl) (rt_live RT Σ3)) by (rewrite LV3; apply in_or_app; right; exact INC2).
    assert (INU3 : In (U, n) (rt_live RT Σ3)) by (rewrite LV3; apply in_or_app; right; exact INU2).
    assert (LIVE6 : Z.of_nat (length (rt_live RT Σ3)) + 3 <= LIVE_MAX)
      by (rewrite LV3, length_app, LV2; cbn [length]; unfold FUZZ_LIVE in LMAX; lia).
    assert (CRED6 : ZHF_TS_COST <= rt_credit RT Σ3) by (rewrite CR2, CR1 in CR3; lia).
    assert (ULEN : zlength (zrepeat 0 n) = n) by (unfold zlength, zrepeat; rewrite repeat_length; lia).
    pose proof (TSY Σ3 F0 fs0 (wz 0x85658) (wz (usp + -48)) gp tp y0 y1 y2 (wz n) (wz U) (wz C) (wz clen) (wz U) (wz n) h4 h5 h6 h7
                  (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 y3 y4 y5 y6 F6 fc6 m6 C U cl clen n buf (zrepeat 0 n) lo
                  FD2 eq_refl eq_refl eq_refl eq_refl TP ltac:(ul) eq_refl CL2 BUF6 BUFL BUFB C0 INC3
                  ltac:(rewrite to_bytes_zerosF; exact BU6) ULEN U0 INU3 UC (fun Σx mx H => proj1 (AF_DRV Σx mx H))
                  ERR6 (ENV_K Σ3 m6 ART6 MI6 ST6 SP3 FRS3 AG6)
                  ltac:(rewrite unsigned_lit by lia; exact TR1) ltac:(rewrite unsigned_lit by lia; exact TR2) ltac:(rewrite unsigned_lit by lia; exact TR3)
                  ltac:(rewrite ESP', unsigned_lit by lia; ul) LIVE6 CRED6) as CS.
    apply (CS T c9 Hc9'). clear CS.
    intros c10 (Σ4 & lk2 & v10 & Hc10 & LV4 & LK2 & LKP2 & FRS4 & SP4 & CR4).
    destruct (ASTA_unpack RT Σ4 _ _ c10 Hc10) as (ms10 & (m7 & RS7 & (ART7 & MI7 & ST7) & PR7 & ERR7 & OUT7') & Hc10'). clear Hc10 Hc9'.
    destruct RS7 as (z0 & z1 & z2 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & z3 & z4 & z5 & z6 & F7 & fc7 & ->).
    rewrite ESP' in ST7, PR7. rewrite FRS3 in PR7. rewrite SP3 in SP4.
    assert (HL3 : forall e, In e (rt_live RT Σ) -> In e (rt_live RT Σ3)) by (intros e He; rewrite LV3; apply in_or_app; right; exact (HL2 e He)).
    assert (AG7 : agree_on KF m m7).
    { apply (STEP_FP (rt_live RT Σ3) _ m6 m7 HL3 PR7); [| exact AG6]. intros x Hx. cbn [outside].
      split; [exact (KF_CH U n x ltac:(ul) USEG (fun p k Hin => UDJ p k (or_intror Hin)) Hx)| exact I]. }
    pose proof (fun so HO => OUT7' so (OUT6 so HO)) as OUT7.
    assert (FA7 : rw_cells bsegs m7 (usp + -48) [CB 8 j0]).
    { apply (STK_FP _ _ m6 m7 _ _ PR7); [lia| cbn [cells_size csize Nat.add]; lia| | exact FA6].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside]. ul. }
    assert (FP7 : rw_cells bsegs m7 (usp + -40) [C8 (wz clen)]).
    { apply (STK_FP _ _ m6 m7 _ _ PR7); [lia| cbn [cells_size csize Nat.add]; lia| | exact FP6].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside]. ul. }
    assert (FB7 : rw_cells bsegs m7 (usp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (STK_FP _ _ m6 m7 _ _ PR7); [lia| cbn [cells_size csize Nat.add]; lia| | exact FB6].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside]. ul. }
    (* S6, then free (compr) *)
    pose proof (fzf_w6 (usp + -48) n C U gp tp z0 z1 z2 v10 i1 i2 i3 i4 i5 i6 i7 s3 s4 s5 s6 s7 s8 s9 s10 s11 z3 z4 z5 z6 F7 fc7 m7) as W.
    to_cps RT AF W c10 Hc10' Σ4 MST. intros c11 Hc11.
    destruct (ASTA_unpack RT Σ4 _ _ c11 Hc11) as (ms11 & -> & Hc11'). clear Hc11 Hc10'.
    assert (LV4' : rt_live RT Σ4 = (lk2 ++ lk1 ++ [(U, n)]) ++ (C, cl) :: rt_live RT Σ) by (rewrite LV4, LV3, LV2, <- !app_assoc; reflexivity).
    assert (POS4 : forall q k, In (q, k) ((lk2 ++ lk1 ++ [(U, n)]) ++ rt_live RT Σ) -> 0 < k).
    { intros q k Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [| exact (LPOS q k Hin)].
      apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [exact (LKP2 q k Hin)|].
      apply in_app_or in Hin. destruct Hin as [Hin|[E|[]]]; [exact (LKP1 q k Hin)| injection E as <- <-; lia]. }
    assert (NEQC : forall q k, In (q, k) ((lk2 ++ lk1 ++ [(U, n)]) ++ rt_live RT Σ) -> q <> C).
    { intros q k Hin. pose proof (POS4 q k Hin). destruct (af_live_disj RT AF Σ4 m7 C cl q k _ _ ART7 LV4' Hin); lia. }
    pose proof (zfn_free RT OUT_rep ERR_rep IO_FP NEEDS Σ4 (PMfd F0 fs0) (wz 0x85660) (wz (usp + -48)) gp tp z0 z1 z2 (wz n) (wz U) (wz C)
                  i1 i2 i3 i4 i5 i6 i7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 z3 z4 z5 z6 F7 fc7 m7 C cl lo (PMfd_fdfs_only _ _) MST
                  ltac:(rewrite LV4'; apply in_or_app; right; left; reflexivity) eq_refl TP ART7 MI7 (COK Σ4 m7 ST7 SP4)
                  (UNW 0x85660 ltac:(do 2 right; left; reflexivity) ltac:(lia))) as CF.
    apply (cps_realizes bsegs _ _ _ c11 CF Hc11'). clear CF.
    intros c12 (Σ5 & v12 & Hc12 & LV5 & FRS5 & SP5 & CR5).
    destruct (ASTA_unpack RT Σ5 _ _ c12 Hc12) as (ms12 & (m8 & RS8 & (ART8 & MI8 & ST8) & PR8) & Hc12'). clear Hc12 Hc11'.
    destruct RS8 as (q0 & q1 & q2 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & q3 & q4 & q5 & q6 & F8 & fc8 & ->).
    rewrite ESP' in ST8, PR8. rewrite FRS4 in PR8, FRS5. rewrite SP4 in SP5.
    rewrite LV4', (live_remove_midF C cl _ _ NEQC) in LV5.
    assert (HL5 : forall e, In e (rt_live RT Σ) -> In e (rt_live RT Σ5)) by (intros e He; rewrite LV5; apply in_or_app; right; exact He).
    destruct (STEP_P (rt_live RT Σ5) m7 m8 HL5 PR8 AG7 ERR7 OUT7) as (AG8 & ERR8 & OUT8).
    stkp STK_P PR8 FA7 FA8. stkp STK_P PR8 FP7 FP8. stkp STK_P PR8 FB7 FB8.
    (* S7, then free (uncompr) *)
    pose proof (fzf_w7 (usp + -48) n C U gp tp q0 q1 q2 v12 k1 k2 k3 k4 k5 k6 k7 s3 s4 s5 s6 s7 s8 s9 s10 s11 q3 q4 q5 q6 F8 fc8 m8) as W.
    to_cps RT AF W c12 Hc12' Σ5 MST. intros c13 Hc13.
    destruct (ASTA_unpack RT Σ5 _ _ c13 Hc13) as (ms13 & -> & Hc13'). clear Hc13 Hc12'.
    assert (LV5' : rt_live RT Σ5 = (lk2 ++ lk1) ++ (U, n) :: rt_live RT Σ) by (rewrite LV5, <- !app_assoc; reflexivity).
    assert (NEQU : forall q k, In (q, k) ((lk2 ++ lk1) ++ rt_live RT Σ) -> q <> U).
    { intros q k Hin.
      assert (0 < k).
      { apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [| exact (LPOS q k Hin)].
        apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [exact (LKP2 q k Hin)| exact (LKP1 q k Hin)]. }
      destruct (af_live_disj RT AF Σ5 m8 U n q k _ _ ART8 LV5' Hin); lia. }
    pose proof (zfn_free RT OUT_rep ERR_rep IO_FP NEEDS Σ5 (PMfd F0 fs0) (wz 0x85668) (wz (usp + -48)) gp tp q0 q1 q2 (wz n) (wz U) (wz U)
                  k1 k2 k3 k4 k5 k6 k7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 q3 q4 q5 q6 F8 fc8 m8 U n lo (PMfd_fdfs_only _ _) MST
                  ltac:(rewrite LV5'; apply in_or_app; right; left; reflexivity) eq_refl TP ART8 MI8 (COK Σ5 m8 ST8 SP5)
                  (UNW 0x85668 ltac:(do 3 right; left; reflexivity) ltac:(lia))) as CF.
    apply (cps_realizes bsegs _ _ _ c13 CF Hc13'). clear CF.
    intros c14 (Σ6 & v14 & Hc14 & LV6 & FRS6 & SP6 & CR6).
    destruct (ASTA_unpack RT Σ6 _ _ c14 Hc14) as (ms14 & (m9 & RS9 & (ART9 & MI9 & ST9) & PR9) & Hc14'). clear Hc14 Hc13'.
    destruct RS9 as (r0 & r1 & r2 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & r3 & r4 & r5 & r6 & F9 & fc9 & ->).
    rewrite ESP' in ST9, PR9. rewrite FRS5 in PR9, FRS6. rewrite SP5 in SP6.
    rewrite LV5', (live_remove_midF U n _ _ NEQU) in LV6.
    assert (HL6 : forall e, In e (rt_live RT Σ) -> In e (rt_live RT Σ6)) by (intros e He; rewrite LV6; apply in_or_app; right; exact He).
    destruct (STEP_P (rt_live RT Σ6) m8 m9 HL6 PR9 AG8 ERR8 OUT8) as (AG9 & ERR9 & OUT9).
    stkp STK_P PR9 FA8 FA9. stkp STK_P PR9 FP8 FP9. stkp STK_P PR9 FB8 FB9.
    (* S8: the epilogue *)
    assert (FR9 : fzf_frame m9 usp j0 (wz clen) s2 s1 s0 ra).
    { unfold fzf_frame. apply (rw_cells_app m9 (usp + -48) [CB 8 j0] _). split; [exact FA9|]. cbn [cells_size csize Nat.add].
      apply (rw_cells_app m9 _ [C8 (wz clen)] _). split; [replace (usp + -48 + Z.of_nat 8) with (usp + -40) by lia; exact FP9|].
      cbn [cells_size csize Nat.add]. replace (usp + -48 + Z.of_nat 8 + Z.of_nat 8) with (usp + -32) by lia. exact FB9. }
    replace (ret_pc (wz 0x85668)) with (wz 0x85668) in Hc14' by (symmetry; apply ret_pc_even; [lia | reflexivity]).
    pose proof (fzf_w8 usp lo (wz 0x85668) gp tp r0 r1 r2 (wz n) (wz U) v14 l1 l2 l3 l4 l5 l6 l7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 r3 r4 r5 r6
                  j0 (wz clen) s2 s1 s0 ra F9 fc9 m9 ST9 ltac:(lia) LO1 USP1 FR9 MI9) as W.
    to_cps RT AF W c14 Hc14' Σ6 MST. intros c15 Hc15.
    apply (FIN c15 Σ6 (lk2 ++ lk1) _ m9 Hc15).
    + intros ms (-> & _). unfold ret_st. do 16 eexists. reflexivity.
    + exact ART9.
    + exact MI9.
    + destruct (ASTA_unpack RT Σ6 _ _ c15 Hc15) as (ms15 & (_ & ST15) & _). exact ST15.
    + exact AG9.
    + exact ERR9.
    + exact OUT9.
    + exact LV6.
    + split; [rewrite length_app; unfold FUZZ_LEAK; lia|]. intros p k Hin. apply in_app_or in Hin. destruct Hin as [H|H]; [exact (LKP2 p k H)| exact (LKP1 p k H)].
    + exact FRS6.
    + exact SP6.
    + rewrite CR6, CR5. rewrite CR2, CR1 in CR3. lia.
Qed.

(* the closing statement, from the two halves: the theorem B/Zf_closed (zp-both-r1, fca20033) re-exports, under its
   section and its Proof using line *)
Theorem fuzz_one_of_walksF : fuzz_one_cps RT OUT_rep ERR_rep IO_FP LIB_A.
Proof using za HMSG HEXIT HCLEN ZOK HZB RT OUT_rep ERR_rep IO_FP RC AF_DRV OUT_loc ERR_loc IO_img NEEDS TFL TSY.
  split; [exact fuzz_one_ret_F| exact fuzz_one_exit_F].
Qed.

End Closed.
