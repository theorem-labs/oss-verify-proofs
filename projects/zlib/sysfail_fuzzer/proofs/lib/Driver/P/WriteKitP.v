(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require F_memcpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require StrFun.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition write_body (s : sysS) (e fd : Z) (src : list Z) (n : Z) (buf_null : bool) (en : Z) : Z * Z * sysS :=
  match desc_of s fd with
  | None => (-1, EBADF, s)
  | Some d =>
    if d_acc d =? O_RDONLY then (-1, EBADF, s)
    else if n >? SSIZE_MAX then (-1, EFAULT, s)
    else if rw_overflows (d_off d) n then (-1, EINVAL, s)
    else
      let cls := entry_class K_WRITE en in
      if n =? 0 then
        if cls =? 2 then (-1, ENOSPC, s)
        else if cls =? 3 then (-1, EIO, s)
        else if cls =? 4 then (-1, EINTR, s)
        else if (cls =? 5) && nonblock d then (-1, EAGAIN, s)
        else (0, e, s)
      else
        let pos := if negb (Z.land (d_status d) O_APPEND =? 0) then s_size s else m64 (d_off d) in
        if pos >=? INT64_MAX then (-1, EFBIG, s)
        else
          let w := if n <? MAX_RW_COUNT then n else MAX_RW_COUNT in
          let w := if w >? INT64_MAX - pos then INT64_MAX - pos else w in
          if buf_null then (-1, EFAULT, s)
          else
            let fin (k : Z) :=
              let s1 := file_copy_in s pos src k in
              let s2 := if pos + k >? s_size s1 then with_size s1 (pos + k) else s1 in
              (k, e, set_slot s2 (fd - FD_BASE) (set_off d (pos + k))) in
            if cls =? 1 then fin (if w >=? 2 then short_count w (entry_arg K_WRITE en) else w)
            else if cls =? 2 then (-1, ENOSPC, s)
            else if cls =? 3 then (-1, EIO, s)
            else if cls =? 4 then (-1, EINTR, s)
            else if (cls =? 5) && nonblock d then (-1, EAGAIN, s)
            else fin w
  end.

Lemma sys_write_body : forall s e fd src n bn,
  sys_write s e fd src n bn = write_body (ticked s K_WRITE) e fd src n bn (entry_of s K_WRITE).
Proof. intros. unfold sys_write. rewrite tick_split. reflexivity. Qed.

 
Lemma rw_cells_CB_split2 : forall segs m A N bs c, (c <= N)%nat -> rw_cells segs m A [CB N bs] ->
  rw_cells segs m A [CB c (firstn c bs)] /\ rw_cells segs m (A + Z.of_nat c) [CB (N - c) (skipn c bs)].
Proof.
  intros segs m A N bs c Hc R.
  pose proof R as W. destruct W as [[W _] _]. cbn [cells_wf cell_wf] in W. destruct W as [W _].
  assert (R2 : rw_cells segs m A ([CB c (firstn c bs)] ++ [CB (N - c) (skipn c bs)])).
  { refine (rw_cells_same_bytes segs m A _ _ _ _ _ R).
    - cbn [app cells_wf cell_wf]. split; [rewrite firstn_length_le by lia; reflexivity |].
      split; [rewrite length_skipn; lia | exact I].
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn.
    - cbn [app cells_size csize]. lia. }
  apply (proj1 (rw_cells_app segs m A _ _)) in R2. destruct R2 as [R1 R2].
  split; [exact R1 |]. cbn [cells_size csize] in R2. rewrite Nat.add_0_r in R2. exact R2.
Qed.

Lemma rw_cells_CB_merge2 : forall segs m A c d xs ys,
  rw_cells segs m A [CB c xs] -> rw_cells segs m (A + Z.of_nat c) [CB d ys] -> rw_cells segs m A [CB (c + d) (xs ++ ys)].
Proof.
  intros segs m A c d xs ys R1 R2.
  pose proof R1 as W1. destruct W1 as [[W1 _] _]. cbn [cells_wf cell_wf] in W1. destruct W1 as [W1 _].
  pose proof R2 as W2. destruct W2 as [[W2 _] _]. cbn [cells_wf cell_wf] in W2. destruct W2 as [W2 _].
  assert (R : rw_cells segs m A ([CB c xs] ++ [CB d ys])).
  { apply (proj2 (rw_cells_app segs m A [CB c xs] [CB d ys])). split; [exact R1 |].
    cbn [cells_size csize]. rewrite Nat.add_0_r. exact R2. }
  refine (rw_cells_same_bytes segs m A _ _ _ _ _ R).
  - cbn [cells_wf cell_wf]. split; [rewrite length_app; lia | exact I].
  - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
  - cbn [app cells_size csize]. lia.
Qed.

 
Lemma memcpy_ZnPS : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (D Sr n : Z) (src junk : list byte),
  0 <= D < 2^64 -> D + n <= 2^64 -> 0 <= Sr < 2^64 -> Sr + n <= 2^64 -> 0 <= n < 2^64 ->
  bytes_at psegsS m Sr src -> length src = Z.to_nat n -> rw_cells psegsS m D [CB (Z.to_nat n) junk] ->
  (Sr + n <= D \/ D + n <= Sr) -> mem_inv psegsS m ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
     munch [(D, D + n)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' D [CB (Z.to_nat n) src] -> bytes_at psegsS m' Sr src ->
     evt psegsS Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (ret_pc ra) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 Sr) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_memcpy) fc None m (seg_rom psegsS)).
Proof.
  intros until junk. intros D0 DH S0 SH N0 SRC LEN DST SEP MI K.
  eapply evt_cut.
  { eapply F_memcpy.memcpy_spec with (src := src) (junk := junk);
      rewrite ?(unsigned_lit D), ?(unsigned_lit Sr), ?(unsigned_lit n) by lia; [exact SRC| exact LEN| exact DST| exact SEP| exact MI]. }
  cbv beta. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & DC & SB).
  subst ms'. rewrite ?(unsigned_lit D), ?(unsigned_lit Sr), ?(unsigned_lit n) in * by lia.
  eapply K; eassumption.
Qed.

 
Lemma sys_cells_size_slot : forall segs B P m m' s i d' z,
  sys_wf s -> 0 <= i < NFD -> desc_ok d' -> 0 <= z < 2 ^ 64 ->
  magree segs P m m' ->
  (forall a, PLAN_TAB B <= a < SYS_END B -> ~ (B + 8 <= a < B + 16) ->
             ~ (B + 88 + 24 * i <= a < B + 88 + 24 * i + 24) -> P a) ->
  sys_cells segs B m s ->
  rw_cells segs m' (B + 8) [C8 (Z_to_bv 64 z)] ->
  rw_cells segs m' (B + 88 + 24 * i) (desc_cells d') ->
  sys_cells segs B m' (set_slot (with_size s z) i d').
Proof.
  intros segs B P m m' s i d' z WF Hi OK Hz HM HP SC SZC SD.
  pose proof WF as WF0. destruct WF0 as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & _).
  unfold NFD in *. change (Z.to_nat 64) with 64%nat in LF.
  assert (HL : (Z.to_nat i < length (s_fds (with_size s z)))%nat) by (cbn [with_size s_fds]; rewrite LF; lia).
  assert (WFz : sys_wf (with_size s z)) by (apply sys_wf_size; assumption).
  assert (WF' : sys_wf (set_slot (with_size s z) i d')) by (apply sys_wf_set_slot; [unfold NFD; exact Hi | exact WFz | exact OK]).
  assert (Hi' : 0 <= i < NFD) by (unfold NFD; exact Hi).
  apply (proj1 (sys_cells_slot segs B m s i WF Hi')) in SC.
  destruct SC as (CA & _ & CL & CP & CC & CPRE & _ & CPOST & CT & CBY & (junk & CS) & _).
  apply (proj2 (sys_cells_slot segs B m' (set_slot (with_size s z) i d') i WF' Hi')).
  rewrite (firstn_set_slot (with_size s z) i d' HL), (skipn_set_slot (with_size s z) i d' HL),
    (fd_slot_set_slot (with_size s z) i d' (proj1 Hi) HL).
  cbn [set_slot with_fds with_size s_absent s_size s_len s_pos s_calls s_tab s_bytes s_fds].
  assert (LPRE : length (firstn (Z.to_nat i) (s_fds s)) = Z.to_nat i) by (rewrite firstn_length_le; lia).
  assert (LPOST : length (skipn (S (Z.to_nat i)) (s_fds s)) = (64 - S (Z.to_nat i))%nat) by (rewrite length_skipn; lia).
  unfold PLAN_TAB, SYS_END, FBYTES, SINK in *.
  refine (conj (rw_cells_magree segs P m m' _ _ HM CA _)
         (conj SZC
         (conj (rw_cells_magree segs P m m' _ _ HM CL _)
         (conj (rw_cells_magree segs P m m' _ _ HM CP _)
         (conj (rw_cells_magree segs P m m' _ _ HM CC _)
         (conj (rw_cells_magree segs P m m' _ _ HM CPRE _)
         (conj SD
         (conj (rw_cells_magree segs P m m' _ _ HM CPOST _)
         (conj (rw_cells_magree segs P m m' _ _ HM CT _)
         (conj (rw_cells_magree segs P m m' _ _ HM CBY _)
         (conj (ex_intro _ junk (rw_cells_magree segs P m m' _ _ HM CS _)) WF'))))))))))).
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
  - intros a Ha. rewrite map_C4_size, LL in Ha. apply HP; lia.
  - intros a Ha. rewrite map_C4_size, LP in Ha. apply HP; lia.
  - intros a Ha. rewrite map_C4_size, LC in Ha. apply HP; lia.
  - intros a Ha. rewrite concat_desc_cells_size, LPRE in Ha. apply HP; lia.
  - intros a Ha. rewrite concat_desc_cells_size, LPOST in Ha. apply HP; lia.
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
  - intros a Ha. change (cells_size [CB 1048576 (map (Z_to_bv 8) (s_bytes s))]) with (1048576 + 0)%nat in Ha.
    rewrite Nat.add_0_r, of_nat_1M in Ha. apply HP; lia.
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
Qed.

Lemma land_ones_id : forall x, 0 <= x < 2 ^ 64 -> Z.land x 18446744073709551615 = x.
Proof. intros x Hx. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. exact Hx. Qed.

 
Lemma map_firstn' : forall {A B : Type} (f : A -> B) n l, map f (firstn n l) = firstn n (map f l).
Proof. intros A B f n. induction n as [|n IH]; intros [|x l]; cbn; try reflexivity. f_equal. apply IH. Qed.

Lemma map_skipn' : forall {A B : Type} (f : A -> B) n l, map f (skipn n l) = skipn n (map f l).
Proof. intros A B f n. induction n as [|n IH]; intros [|x l]; cbn; try reflexivity. apply IH. Qed.

Lemma map_bv_byte : forall (l : list byte), map (Z_to_bv 8) (map bv_unsigned l) = l.
Proof.
  induction l as [|x l IH]; cbn; [reflexivity |]. f_equal; [| exact IH].
  first [apply Z_to_bv_bv_unsigned | apply bv_eq; rewrite Z_to_bv_unsigned; apply bv_wrap_small; apply bv_unsigned_in_range].
Qed.

 
Lemma copy_bytes_eq : forall (b : list Z) (srcb : list byte) (P : Z) (c : nat),
  0 <= P -> length b = 1048576%nat -> (Z.to_nat P + c <= 1048576)%nat -> (c <= length srcb)%nat ->
  map (Z_to_bv 8) (upd_range b P (firstn c (map bv_unsigned srcb))) =
  firstn (Z.to_nat P) (map (Z_to_bv 8) b) ++ firstn c srcb ++ skipn (Z.to_nat P + c) (map (Z_to_bv 8) b).
Proof.
  intros b srcb P c HP HL HPc Hc. unfold upd_range.
  assert (LX : length (firstn c (map bv_unsigned srcb)) = c) by (rewrite firstn_length_le; [reflexivity | rewrite length_map; lia]).
  rewrite LX, HL.
  rewrite (firstn_all2 (n := (1048576 - Z.to_nat P)%nat)) by (rewrite LX; lia).
  rewrite !map_app, !map_firstn', !map_skipn', map_bv_byte. reflexivity.
Qed.

Lemma sys_cells_bytes_sink : forall segs B P m m' s b sj,
  sys_wf (with_bytes s b) ->
  magree segs P m m' ->
  (forall a, PLAN_TAB B <= a < SYS_END B -> ~ (FBYTES B <= a < FBYTES B + 1048576) -> ~ (SINK B <= a < SINK B + 4096) ->
             P a) ->
  sys_cells segs B m s ->
  rw_cells segs m' (FBYTES B) [CB 1048576 (map (Z_to_bv 8) b)] ->
  rw_cells segs m' (SINK B) [CB 4096 sj] ->
  sys_cells segs B m' (with_bytes s b).
Proof.
  intros segs B P m m' s b sj WF' HM HP SC HB HS.
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot segs B m s 0 WF H0)) in SC.
  destruct SC as (CA & CSZ & CL & CP & CC & CPRE & CD & CPOST & CT & _ & _ & _).
  apply (proj2 (sys_cells_slot segs B m' (with_bytes s b) 0 WF' H0)).
  cbn [with_bytes s_absent s_size s_len s_pos s_calls s_fds s_tab s_bytes].
  pose proof WF as WF0. destruct WF0 as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & _).
  unfold NFD in LF. change (Z.to_nat 64) with 64%nat in LF.
  unfold PLAN_TAB, SYS_END, FBYTES, SINK in *.
  refine (conj (rw_cells_magree segs P m m' _ _ HM CA _)
         (conj (rw_cells_magree segs P m m' _ _ HM CSZ _)
         (conj (rw_cells_magree segs P m m' _ _ HM CL _)
         (conj (rw_cells_magree segs P m m' _ _ HM CP _)
         (conj (rw_cells_magree segs P m m' _ _ HM CC _)
         (conj (rw_cells_magree segs P m m' _ _ HM CPRE _)
         (conj (rw_cells_magree segs P m m' _ _ HM CD _)
         (conj (rw_cells_magree segs P m m' _ _ HM CPOST _)
         (conj (rw_cells_magree segs P m m' _ _ HM CT _)
         (conj HB (conj (ex_intro _ sj HS) WF'))))))))))).
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
  - intros a Ha. rewrite map_C4_size, LL in Ha. apply HP; lia.
  - intros a Ha. rewrite map_C4_size, LP in Ha. apply HP; lia.
  - intros a Ha. rewrite map_C4_size, LC in Ha. apply HP; lia.
  - intros a Ha. rewrite concat_desc_cells_size in Ha.
    replace (length (firstn (Z.to_nat 0) (s_fds s))) with 0%nat in Ha by reflexivity. exfalso. lia.
  - intros a Ha. rewrite desc_cells_size in Ha. apply HP; lia.
  - intros a Ha. rewrite concat_desc_cells_size, length_skipn, LF in Ha. apply HP; lia.
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
Qed.

Lemma with_size_same : forall s, with_size s (s_size s) = s.
Proof. intros [a b c d e f g h]. reflexivity. Qed.

 
Local Ltac fix_ret :=
  match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
    replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia | reflexivity])
  end.

 
 
Lemma sink_lk_sj2_gen : forall (N : nat) (m m' : word -> option byte) (sj : list byte) (k j : Z),
  Z.of_nat N = 4096 -> k - j < 4096 -> 0 <= j < k -> k < 2 ^ 31 ->
  munch [(AddrPS.d_sink, AddrPS.d_sink + (k - j))] m m' -> wmono psegsS m m' ->
  rw_cells psegsS m (AddrPS.d_sink + Z.of_nat (Z.to_nat (k - j)))
    [CB (N - Z.to_nat (k - j)) (skipn (Z.to_nat (k - j)) sj)] ->
  rw_cells psegsS m' (AddrPS.d_sink + Z.of_nat (Z.to_nat (k - j)))
    [CB (N - Z.to_nat (k - j)) (skipn (Z.to_nat (k - j)) sj)].
Proof.
  intros N m m' sj k j HN KJ JK K31 MU' WM' SJ2.
  pose proof (rw_cells_magree psegsS _ m m' _ _ (magree_of_munch psegsS _ m m' MU' WM') SJ2) as SJ2'.
  specialize (SJ2' ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
  exact SJ2'.
Qed.



Lemma sink_last_k : forall (Q : machine_state -> Prop) sp gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s5 s6 s7 s8 s9
    s10 s11 t3' t4' t5' t6' (F : bvmap 5 word) (fc : bv 32) (m m' : word -> option byte) (buf : word)
    (src sj : list byte) (k j : Z),
  k - j < 4096 -> 0 <= j < k -> k <= Z.of_nat (length src) -> k < 2 ^ 31 ->
  bytes_at psegsS m (bv_unsigned buf) src ->
  (bv_unsigned buf + Z.of_nat (length src) <= AddrPS.d_sink \/ AddrPS.d_sink + 4096 <= bv_unsigned buf) ->
  munch [(AddrPS.d_sink, AddrPS.d_sink + (k - j))] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
  rw_cells psegsS m (AddrPS.d_sink + Z.of_nat (Z.to_nat (k - j)))
    [CB (4096 - Z.to_nat (k - j)) (skipn (Z.to_nat (k - j)) sj)] ->
  rw_cells psegsS m' AddrPS.d_sink [CB (Z.to_nat (k - j)) (firstn (Z.to_nat (k - j)) (skipn (Z.to_nat j) src))] ->
  (forall ra' t0' t1' t2' s4' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' sj',
     munch [(AddrPS.d_sink, AddrPS.d_sink + 4096)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' AddrPS.d_sink [CB 4096 sj'] -> bytes_at psegsS m' (bv_unsigned buf) src ->
     evt psegsS Q (MS (mkR ra' sp gp tp t0' t1' t2' buf (Z_to_bv 64 k) a0' a1' a2' a3' a4' a5' a6' a7'
                       (Z_to_bv 64 k) (Z_to_bv 64 AddrPS.d_sink) s4' s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                   F (Z_to_bv 64 (addr! (AddrPS.f_tramp_sys_write + 0x348))) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_tramp_sys_write + 0x340))) sp gp tp t0' t1' t2' buf (Z_to_bv 64 k)
                        (Z_to_bv 64 AddrPS.d_sink) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 j) (Z_to_bv 64 AddrPS.d_sink)
                        (Z_to_bv 64 (k - j)) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                   F (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_tramp_sys_write + 0x340)))) fc None m' (seg_rom psegsS)).
Proof.
  intros until j. intros KJ JK KL K31 SRC SEPS MU' WM' MI' SJ2 DC K.
  pose proof (Mem.bytes_at_bound _ _ _ _ SRC) as SB0.
  pose proof (sink_lk_sj2_gen 4096 m m' sj k j eq_refl KJ JK K31 MU' WM' SJ2) as SJ2'.
  pose proof (rw_cells_CB_merge2 psegsS m' AddrPS.d_sink _ _ _ _ DC SJ2') as SJM.
  replace (Z.to_nat (k - j) + (4096 - Z.to_nat (k - j)))%nat with 4096%nat in SJM by lia.
  assert (MUc : munch [(AddrPS.d_sink, AddrPS.d_sink + 4096)] m m').
  { refine (munch_weaken _ _ m m' _ MU'). intros x [Hx _]. cbn [outside]. split; [lia | exact I]. }
  assert (SRC' : bytes_at psegsS m' (bv_unsigned buf) src).
  { apply (bytes_at_transport psegsS _ m m' _ _ SRC MU'). cbn [disjoint_from]. split; [lia | exact I]. }
  clear SJ2 SJ2' DC MU'.
  fix_ret.
  lstep. lstep. if_cases KX; zify_cond KX.
  + exfalso. lia.
  + abstract (replace (k - j + j) with k by lia; eapply K; [exact MUc | exact WM' | exact MI' | exact SJM | exact SRC']).
Qed.

 
Lemma sink_last : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s4 a0 a1 a2 a3 a4 a5 a6 a7
    s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (buf : word)
    (src sj : list byte) (k j : Z),
  k - j < 4096 -> 0 <= j < k -> k <= Z.of_nat (length src) -> k < 2 ^ 31 ->
  bytes_at psegsS m (bv_unsigned buf) src ->
  rw_cells psegsS m AddrPS.d_sink [CB 4096 sj] ->
  (bv_unsigned buf + Z.of_nat (length src) <= AddrPS.d_sink \/ AddrPS.d_sink + 4096 <= bv_unsigned buf) ->
  mem_inv psegsS m ->
  (forall ra' t0' t1' t2' s4' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' sj',
     munch [(AddrPS.d_sink, AddrPS.d_sink + 4096)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' AddrPS.d_sink [CB 4096 sj'] -> bytes_at psegsS m' (bv_unsigned buf) src ->
     evt psegsS Q (MS (mkR ra' sp gp tp t0' t1' t2' buf (Z_to_bv 64 k) a0' a1' a2' a3' a4' a5' a6' a7'
                       (Z_to_bv 64 k) (Z_to_bv 64 AddrPS.d_sink) s4' s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                   F (Z_to_bv 64 (addr! (AddrPS.f_tramp_sys_write + 0x348))) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR ra sp gp tp t0 t1 t2 buf (Z_to_bv 64 k) a0 a1 a2 a3 a4 a5 a6 a7
                    (Z_to_bv 64 j) (Z_to_bv 64 AddrPS.d_sink) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (addr! (AddrPS.f_tramp_sys_write + 0x320))) fc None m (seg_rom psegsS)).
Proof.
  intros until j. intros KJ JK KL K31 SRC SJ SEPS MI K.
  pose proof (Mem.bytes_at_bound _ _ _ _ SRC) as SB0.
  lstep. lstep. lstep. if_cases KC; zify_cond KC.
  2: { exfalso. lia. }
  lstep. lstep. lstep. lstep.
  destruct (rw_cells_CB_split2 psegsS m AddrPS.d_sink 4096 sj (Z.to_nat (k - j)) ltac:(lia) SJ) as [SJ1 SJ2].
  pose proof (InitMem.bytes_at_slice psegsS m _ src (Z.to_nat j) (Z.to_nat (k - j)) SRC ltac:(lia)) as SL.
  rewrite Z2Nat.id in SL by lia.
  eapply (memcpy_ZnPS Q m F fc) with (D := AddrPS.d_sink) (Sr := bv_unsigned buf + j) (n := k - j)
    (src := firstn (Z.to_nat (k - j)) (skipn (Z.to_nat j) src)) (junk := firstn (Z.to_nat (k - j)) sj).
  1-5: lia.
  1: exact SL.
  1: rewrite firstn_length_le; [lia | rewrite length_skipn; lia].
  1: exact SJ1.
  1: lia.
  1: exact MI.
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU' WM' MI' DC SB.
  exact (sink_last_k Q sp gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
           F fc m m' buf src sj k j KJ JK KL K31 SRC SEPS MU' WM' MI' SJ2 DC K).
Qed.

 
Lemma wk_evt_if : forall segs Q R F (c : bool) a b fc rv m ro,
  (c = true -> evt segs Q (MS R F a fc rv m ro)) ->
  (c = false -> evt segs Q (MS R F b fc rv m ro)) ->
  evt segs Q (MS R F (if c then a else b) fc rv m ro).
Proof. intros segs Q R F c a b fc rv m ro T E. destruct c; [exact (T eq_refl) | exact (E eq_refl)]. Qed.

Lemma sink_loop : forall (Q : machine_state -> Prop) (nn : nat) ra sp gp tp t0 t1 t2 s4 a0 a1 a2 a3 a4 a5 a6 a7
    s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (buf : word)
    (src sj : list byte) (k j : Z),
  k - j <= 4096 * Z.of_nat nn -> 0 <= j < k -> k <= Z.of_nat (length src) -> k < 2 ^ 31 ->
  bytes_at psegsS m (bv_unsigned buf) src ->
  rw_cells psegsS m AddrPS.d_sink [CB 4096 sj] ->
  (bv_unsigned buf + Z.of_nat (length src) <= AddrPS.d_sink \/ AddrPS.d_sink + 4096 <= bv_unsigned buf) ->
  mem_inv psegsS m ->
  (forall ra' t0' t1' t2' s4' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' sj',
     munch [(AddrPS.d_sink, AddrPS.d_sink + 4096)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' AddrPS.d_sink [CB 4096 sj'] -> bytes_at psegsS m' (bv_unsigned buf) src ->
     evt psegsS Q (MS (mkR ra' sp gp tp t0' t1' t2' buf (Z_to_bv 64 k) a0' a1' a2' a3' a4' a5' a6' a7'
                       (Z_to_bv 64 k) (Z_to_bv 64 AddrPS.d_sink) s4' s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                   F (Z_to_bv 64 (addr! (AddrPS.f_tramp_sys_write + 0x348))) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR ra sp gp tp t0 t1 t2 buf (Z_to_bv 64 k) a0 a1 a2 a3 a4 a5 a6 a7
                    (Z_to_bv 64 j) (Z_to_bv 64 AddrPS.d_sink) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (addr! (AddrPS.f_tramp_sys_write + 0x320))) fc None m (seg_rom psegsS)).
Proof.
  intros Q nn. induction nn as [| nn IH]; intros until j; intros KJ JK KL K31 SRC SJ SEPS MI K.
  { exfalso. cbn [Z.of_nat] in KJ. lia. }
  destruct (Z_lt_le_dec (k - j) 4096) as [KL4 | KG4].
  { eapply sink_last; [exact KL4 | exact JK | exact KL | exact K31 | exact SRC | exact SJ | exact SEPS | exact MI
                     | exact K]. }
  pose proof (Mem.bytes_at_bound _ _ _ _ SRC) as SB0.
  lstep. lstep. lstep. if_cases KC; zify_cond KC.
  - exfalso. lia.
  -  
    lstep. lstep. lstep. lstep. lstep.
    destruct (rw_cells_CB_split2 psegsS m AddrPS.d_sink 4096 sj 4096 ltac:(lia) SJ) as [SJ1 SJ2].
    pose proof (InitMem.bytes_at_slice psegsS m _ src (Z.to_nat j) 4096 SRC ltac:(lia)) as SL.
    rewrite Z2Nat.id in SL by lia.
    eapply (memcpy_ZnPS Q m F fc) with (D := AddrPS.d_sink) (Sr := bv_unsigned buf + j) (n := 4096)
      (src := firstn 4096 (skipn (Z.to_nat j) src)) (junk := firstn 4096 sj).
    1-5: lia.
    1: exact SL.
    1: rewrite firstn_length_le; [reflexivity | rewrite length_skipn; lia].
    1: exact SJ1.
    1: lia.
    1: exact MI.
    intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU' WM' MI' DC SB.
    pose proof (rw_cells_magree psegsS _ m m' _ _ (magree_of_munch psegsS _ m m' MU' WM') SJ2) as SJ2'.
    specialize (SJ2' ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
    pose proof (rw_cells_CB_merge2 psegsS m' AddrPS.d_sink _ _ _ _ DC SJ2') as SJM.
    change (4096 + (4096 - 4096))%nat with 4096%nat in SJM.
    assert (MUc : munch [(AddrPS.d_sink, AddrPS.d_sink + 4096)] m m').
    { refine (munch_weaken _ _ m m' _ MU'). intros x [Hx _]. cbn [outside]. split; [lia | exact I]. }
    assert (SRC' : bytes_at psegsS m' (bv_unsigned buf) src).
    { apply (bytes_at_transport psegsS _ m m' _ _ SRC MU'). cbn [disjoint_from]. split; [lia | exact I]. }
    fix_ret.
    lstep. lstep. apply wk_evt_if; intros KX.
    1: zify_cond KX.
    2: zify_cond KX.
    +  
      eapply IH with (j := 4096 + j) (src := src) (sj := firstn 4096 (skipn (Z.to_nat j) src) ++ skipn 4096 sj).
      1: (rewrite Nat2Z.inj_succ in KJ; lia).
      1-3: lia.
      1: exact SRC'.
      1: exact SJM.
      1: exact SEPS.
      1: exact MI'.
      intros ra'' t0'' t1'' t2'' s4'' a0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' m'' sj'' MU'' WM'' MI'' SJ'' SRC''.
      apply K with (sj' := sj''); [exact (munch_trans _ _ _ _ MUc MU'') | exact (wmono_trans psegsS _ _ _ WM' WM'') | exact MI'' | exact SJ''
               | exact SRC''].
    + first [replace (4096 + j) with k by lia | match goal with |- ?G => idtac "NOREP2" G end].
      eapply K; [exact MUc | exact WM' | exact MI' | exact SJM | exact SRC'].
Qed.

 
Local Ltac tail_close FR ST sp m MU MU2 MU3 WM MI ERRK SCK SEP1 SEP2 SEP3 WF Hi OKD CD' CSZ s fd :=
  release_frame FR ST (bv_unsigned sp);
  try (replace (bv_unsigned sp - 80 + 80) with (bv_unsigned sp) by lia; rewrite (Z_to_bv_unsigned_id sp));
  apply evt_done; unfold tramp_sys_write_post, WRITE_DEPTH;
  do 15 eexists; split; [reflexivity |];
  split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |]; split;
  [ unfold FD_BASE;
    lazymatch type of MU3 with munch ?W3 m ?m1 =>
      refine (sys_cells_size_slot psegsS AddrPS.d_fabsent _ m m1 s (fd - 3) _ _ WF Hi _ _
                (magree_of_munch psegsS W3 m m1 MU3 WM) _ (proj1 SCK) CSZ _)
    end;
    [ unfold desc_ok, set_off; cbn [d_used d_acc d_status d_cloexec d_off];
      let O1 := fresh "O" in let O2 := fresh "O" in let O3 := fresh "O" in let O4 := fresh "O" in let O5 := fresh "O" in
      destruct OKD as (O1 & O2 & O3 & O4 & O5); unfold INT64_MAX in *; repeat split; lia
    | unfold INT64_MAX in *; lia
    | let a := fresh "a" in let Ha := fresh "Ha" in let Hn1 := fresh "Hn" in let Hn2 := fresh "Hn" in
      intros a Ha Hn1 Hn2; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I;
      destruct SEP1, SEP2, SEP3; lia
    | unfold desc_cells, set_off; cbn [d_used d_acc d_status d_cloexec d_off];
      refine (rwc_at _ _ _ _ _ _ CD'); lia ]
  | rewrite Z_to_bv_unsigned_id;
    lazymatch type of MU2 with munch ?W2 m ?m1 =>
      refine (rw_cells_magree psegsS _ m m1 _ _ (magree_of_munch psegsS W2 m m1 MU2 WM) (proj1 ERRK) _);
      let a := fresh "a" in let Ha := fresh "Ha" in
      intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia
    end ].

 
Lemma write_tail : forall ra sp gp tp t0 t1 t2 s2 s3 s4 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 ra'
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd k P lo : Z)
    (fj : list byte) (s0o s1o s2o s3o s4o s5o s6o s7o : word) (d : desc),
  3 <= fd < 67 -> fd_slot s (fd - 3) = d ->
  0 <= P -> 0 <= k -> P + k <= INT64_MAX ->
  sys_cells psegsS AddrPS.d_fabsent m s ->
  rw_cells psegsS m (errno_addr tp) [C4 errv] ->
  stk psegsS m lo (bv_unsigned sp - 80) -> (lo <= bv_unsigned sp - 80)%Z ->
  rw_cells psegsS m (bv_unsigned sp - 80) [CB 8 fj; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrPS.d_fabsent <= bv_unsigned sp - 80 \/ bv_unsigned sp <= PLAN_TAB AddrPS.d_fabsent)%Z ->
  (SYS_END AddrPS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrPS.d_fabsent)%Z ->
  evt psegsS (tramp_sys_write_post psegsS AddrPS.d_fabsent ra sp gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 F fc lo m
                k (bv_unsigned errv)
                (set_slot (if P + k >? s_size s then with_size s (P + k) else s) (fd - FD_BASE) (set_off d (P + k))))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp - 80)) gp tp t0 t1 t2 buf (Z_to_bv 64 k) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
               (Z_to_bv 64 AddrPS.d_fabsent) (Z_to_bv 64 (AddrPS.d_fabsent + 24 * (fd - 3) + 104)) (Z_to_bv 64 P)
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrPS.f_tramp_sys_write + 0x348))) fc None m (seg_rom psegsS)).
Proof.
  intros until d. intros FIN DS HP0 HK0 HPK SC ERR ST LO FR MI SEP1 SEP2 SEP3.
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3.
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD. rewrite DS in OKD.
  apply (proj1 (sys_cells_slot psegsS AddrPS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (_ & CSZ & _ & _ & _ & _ & CD & _ & _ & _ & _ & _).
  match type of CSZ with rw_cells _ _ ?A _ => replace A with (addr! (AddrPS.d_fabsent + 8)) in CSZ by reflexivity end.
  rewrite DS in CD. destruct d as [du da dst dcx doff]. unfold desc_ok in OKD.
  cbn [d_used d_acc d_status d_cloexec d_off] in OKD.
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  replace (AddrPS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrPS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  pose proof (conj ERR I) as ERRK. clear ERR.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (addr! (AddrPS.d_fabsent - 1054208), addr! (AddrPS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (addr! (AddrPS.d_fabsent + 8), addr! (AddrPS.d_fabsent + 16));
                          (AddrPS.d_fabsent + 24 * (fd - 3) + 104, AddrPS.d_fabsent + 24 * (fd - 3) + 112)]%Z m) as MU2.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4);
                          (addr! (AddrPS.d_fabsent + 8), addr! (AddrPS.d_fabsent + 16));
                          (AddrPS.d_fabsent + 24 * (fd - 3) + 104, AddrPS.d_fabsent + 24 * (fd - 3) + 112)]%Z m) as MU3.
  assert (SZR : 0 <= s_size s < 2 ^ 64) by (destruct WF as (_ & _ & _ & _ & _ & _ & _ & _ & SZ & _); exact SZ).
  lstep. lstep. lstep. if_cases KS; zify_cond KS.
  -  
    try rewrite (land_ones_id (k + P) ltac:(unfold INT64_MAX in HPK; lia)) in KS.
    try rewrite (land_ones_id (s_size s) SZR) in KS.
    replace (P + k >? s_size s) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
    match goal with |- context [set_slot s ?i ?d] =>
      replace (set_slot s i d) with (set_slot (with_size s (s_size s)) i d) by (rewrite (with_size_same s); reflexivity) end.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    replace (k + P) with (P + k) in * by lia.
    tail_close FR ST sp m MU MU2 MU3 WM MI ERRK SCK SEP1 SEP2 SEP3 WF Hi OKD CD CSZ s fd.
  -  
    try rewrite (land_ones_id (k + P) ltac:(unfold INT64_MAX in HPK; lia)) in KS.
    try rewrite (land_ones_id (s_size s) SZR) in KS.
    replace (P + k >? s_size s) with true by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_lt; lia).
    lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    replace (k + P) with (P + k) in * by lia.
    tail_close FR ST sp m MU MU2 MU3 WM MI ERRK SCK SEP1 SEP2 SEP3 WF Hi OKD CD CSZ s fd.
Qed.

 
Lemma stk_transport_mrd : forall W m m' lo hi,
  stk psegsS m lo hi -> munch W m m' -> wmono psegsS m m' ->
  (forall x, (lo <= x < hi)%Z -> outside W x \/ exists b, mrd psegsS m' (wa x) = Some b) ->
  stk psegsS m' lo hi.
Proof.
  intros W m m' lo hi (H1 & H2 & H) Hm Hw Hcase. split; [lia |]. split; [lia |].
  intros a Ha. destruct (H a Ha) as [Hwa (b & Hb)]. split; [apply Hw; exact Hwa |].
  destruct (Hcase a Ha) as [Ho | (b' & Hb')].
  - exists b. unfold mrd in *. rewrite Hm; [exact Hb |]. rewrite wa_unsigned by lia. exact Ho.
  - exists b'. exact Hb'.
Qed.

Lemma rw_cells_mrd : forall m A cs x, rw_cells psegsS m A cs -> A <= x < A + Z.of_nat (cells_size cs) ->
  exists b, mrd psegsS m (wa x) = Some b.
Proof.
  intros m A cs x [[W [HA [HL HB]]] _] Hx.
  assert (Hi : (Z.to_nat (x - A) < length (cells_bytes cs))%nat) by (rewrite cells_bytes_length by exact W; lia).
  specialize (HB _ Hi). rewrite Z2Nat.id in HB by lia. replace (A + (x - A)) with x in HB by lia.
  destruct (nth_error (cells_bytes cs) (Z.to_nat (x - A))) as [b |] eqn:E.
  - exists b. exact HB.
  - apply nth_error_None in E. lia.
Qed.

Lemma with_bytes_same : forall s, with_bytes s (s_bytes s) = s.
Proof. intros [a b c d e f g h]. reflexivity. Qed.

 
Lemma write_at_314 : forall ra sp gp tp t0 t1 t2 s3 s4 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 ra'
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd k P lo j : Z)
    (fj src : list byte) (s0o s1o s2o s3o s4o s5o s6o s7o : word) (d : desc),
  3 <= fd < 67 -> fd_slot s (fd - 3) = d ->
  0 <= P -> 0 <= j <= k -> P + k <= INT64_MAX -> k < 2 ^ 31 -> k <= Z.of_nat (length src) ->
  bytes_at psegsS m (bv_unsigned buf) src ->
  (bv_unsigned buf + Z.of_nat (length src) <= PLAN_TAB AddrPS.d_fabsent \/ SYS_END AddrPS.d_fabsent <= bv_unsigned buf)%Z ->
  sys_cells psegsS AddrPS.d_fabsent m s ->
  rw_cells psegsS m (errno_addr tp) [C4 errv] ->
  stk psegsS m lo (bv_unsigned sp - 80) -> (lo <= bv_unsigned sp - 80)%Z ->
  rw_cells psegsS m (bv_unsigned sp - 80) [CB 8 fj; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrPS.d_fabsent <= bv_unsigned sp - 80 \/ bv_unsigned sp <= PLAN_TAB AddrPS.d_fabsent)%Z ->
  (SYS_END AddrPS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrPS.d_fabsent)%Z ->
  evt psegsS (tramp_sys_write_post psegsS AddrPS.d_fabsent ra sp gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 F fc lo m
                k (bv_unsigned errv)
                (set_slot (if P + k >? s_size s then with_size s (P + k) else s) (fd - FD_BASE) (set_off d (P + k))))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp - 80)) gp tp t0 t1 t2 buf (Z_to_bv 64 k) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 j) s3 s4
               (Z_to_bv 64 AddrPS.d_fabsent) (Z_to_bv 64 (AddrPS.d_fabsent + 24 * (fd - 3) + 104)) (Z_to_bv 64 P)
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrPS.f_tramp_sys_write + 0x314))) fc None m (seg_rom psegsS)).
Proof.
  intros until d. intros FIN DS HP0 HJ HPK K31 KL SRC SEPS SC ERR ST LO FR MI SEP1 SEP2 SEP3.
  lstep. if_cases KJ; zify_cond KJ.
  -  
    eapply write_tail; [exact FIN | exact DS | lia | lia | exact HPK | exact SC | exact ERR | exact ST | exact LO | exact FR
                       | exact MI | exact SEP1 | exact SEP2 | exact SEP3].
  -  
    lstep. lstep.
    pose proof SC as SCv. destruct SCv as (_ & _ & _ & _ & (sj & CS) & WF).
    pose proof SC as SCv. destruct SCv as (_ & _ & _ & CBY & _ & _).
    unfold SINK, FBYTES, PLAN_TAB, SYS_END in CS, CBY, SEPS, SEP2, SEP3.
    eapply (sink_loop _ (Z.to_nat (k - j))) with (src := src) (sj := sj).
    1-4: lia.
    1: exact SRC.
    1: exact CS.
    1: lia.
    1: exact MI.
    intros ra'' t0'' t1'' t2'' s4'' a0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' m'' sj'' MUs WMs MIs SJs SRCs.
    pose proof (magree_of_munch psegsS _ m m'' MUs WMs) as MG.
    assert (SC'' : sys_cells psegsS AddrPS.d_fabsent m'' s).
    { rewrite <- (with_bytes_same s).
      refine (sys_cells_bytes_sink psegsS AddrPS.d_fabsent _ m m'' s (s_bytes s) sj'' _ MG _ SC _ SJs).
      - rewrite with_bytes_same. exact WF.
      - intros x Hx Hb Hs. cbn [outside]. unfold SINK, FBYTES in Hs. split; [lia | exact I].
      - refine (rw_cells_magree psegsS _ m m'' _ _ MG CBY _). intros x Hx.
        change (cells_size [CB 1048576 (map (Z_to_bv 8) (s_bytes s))]) with (1048576 + 0)%nat in Hx.
        rewrite Nat.add_0_r, of_nat_1M in Hx. cbn [outside]. split; [lia | exact I]. }
    assert (ERR'' : rw_cells psegsS m'' (errno_addr tp) [C4 errv]).
    { refine (rw_cells_magree psegsS _ m m'' _ _ MG ERR _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
      split; [lia | exact I]. }
    assert (FR'' : rw_cells psegsS m'' (bv_unsigned sp - 80)
                     [CB 8 fj; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra]).
    { refine (rw_cells_magree psegsS _ m m'' _ _ MG FR _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
      split; [lia | exact I]. }
    assert (ST'' : stk psegsS m'' lo (bv_unsigned sp - 80)).
    { eapply stk_transport_mrd; [exact ST | exact MUs | exact WMs |].
      intros x Hx. destruct (Z_lt_le_dec x AddrPS.d_sink) as [L1 | L1]; [left; cbn [outside]; split; [lia | exact I] |].
      destruct (Z_lt_le_dec x (AddrPS.d_sink + 4096)) as [L2 | L2].
      - right. apply (rw_cells_mrd m'' _ _ x SJs). cbn [cells_size csize]. lia.
      - left. cbn [outside]. split; [lia | exact I]. }
    eapply evt_mono.
    + eapply write_tail; [exact FIN | exact DS | lia | lia | exact HPK | exact SC'' | exact ERR'' | exact ST'' | exact LO
                         | exact FR'' | exact MIs | exact SEP1 | | ].
      * unfold SYS_END, PLAN_TAB. exact SEP2.
      * unfold SYS_END, PLAN_TAB. exact SEP3.
    + intros ms' HP. unfold tramp_sys_write_post in HP |- *.
      destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                      EQ & MU' & WM' & MI' & ST' & SC' & ER').
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [exact EQ |]. split.
      { refine (munch_trans _ _ _ _ (munch_weaken _ _ m m'' _ MUs) MU').
        intros x Hx. cbn [outside] in Hx |- *. unfold PLAN_TAB, SYS_END in Hx. split; [lia | exact I]. }
      split; [exact (wmono_trans psegsS _ _ _ WMs WM') |].
      exact (conj MI' (conj ST' (conj SC' ER'))).
Qed.

 
Lemma nat_1M_le : forall p : Z, 0 <= p <= 1048576 -> (Z.to_nat p <= 1048576)%nat.
Proof. intros p Hp. apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. rewrite of_nat_1M. lia. Qed.

Lemma nat_1M_sub : forall p q : Z, 0 <= p -> 0 <= q -> p + q <= 1048576 -> (Z.to_nat q <= 1048576 - Z.to_nat p)%nat.
Proof.
  intros p q Hp Hq H. apply Nat2Z.inj_le. rewrite Nat2Z.inj_sub by (apply nat_1M_le; lia).
  rewrite !Z2Nat.id by lia. rewrite of_nat_1M. lia.
Qed.

Lemma nat_1M_add : forall p q : Z, 0 <= p -> 0 <= q -> p + q <= 1048576 -> (Z.to_nat p + Z.to_nat q <= 1048576)%nat.
Proof. intros p q Hp Hq H. rewrite <- Z2Nat.inj_add by lia. apply nat_1M_le. lia. Qed.

Lemma to_nat_1M : Z.to_nat 1048576 = 1048576%nat.
Proof. apply Nat2Z.inj. rewrite Z2Nat.id by lia. rewrite of_nat_1M. reflexivity. Qed.

Lemma fb_addr : forall P, 0 <= P -> AddrPS.d_fbytes + P = AddrPS.d_fabsent - 1052672 + Z.of_nat (Z.to_nat P).
Proof. intros P HP. rewrite Z2Nat.id by exact HP. lia. Qed.

Lemma fb_addr2 : forall P q, 0 <= P ->
  AddrPS.d_fabsent - 1052672 + Z.of_nat (Z.to_nat P) + q = AddrPS.d_fbytes + P + q.
Proof. intros P q HP. rewrite Z2Nat.id by exact HP. lia. Qed.

Lemma bytes_range : forall (l : list byte), Forall (fun x => 0 <= x < 256) (map bv_unsigned l).
Proof.
  intros l. apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as (b & <- & _).
  pose proof (bv_unsigned_in_range _ b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

 
Lemma write_at_mc : forall ra sp gp tp t0 t1 t2 s3 s4 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd k P lo c : Z)
    (fj src : list byte) (s0o s1o s2o s3o s4o s5o s6o s7o : word) (d : desc),
  3 <= fd < 67 -> fd_slot s (fd - 3) = d ->
  0 <= P < 1048576 -> 1 <= k -> P + k <= INT64_MAX -> k < 2 ^ 31 -> c = zmin (1048576 - P) k ->
  k <= Z.of_nat (length src) ->
  bytes_at psegsS m (bv_unsigned buf) src ->
  (bv_unsigned buf + Z.of_nat (length src) <= PLAN_TAB AddrPS.d_fabsent \/ SYS_END AddrPS.d_fabsent <= bv_unsigned buf)%Z ->
  sys_cells psegsS AddrPS.d_fabsent m s ->
  rw_cells psegsS m (errno_addr tp) [C4 errv] ->
  stk psegsS m lo (bv_unsigned sp - 80) -> (lo <= bv_unsigned sp - 80)%Z ->
  rw_cells psegsS m (bv_unsigned sp - 80) [CB 8 fj; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrPS.d_fabsent <= bv_unsigned sp - 80 \/ bv_unsigned sp <= PLAN_TAB AddrPS.d_fabsent)%Z ->
  (SYS_END AddrPS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrPS.d_fabsent)%Z ->
  let s1 := file_copy_in s P (map bv_unsigned src) k in
  evt psegsS (tramp_sys_write_post psegsS AddrPS.d_fabsent ra sp gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 F fc lo m
                k (bv_unsigned errv)
                (set_slot (if P + k >? s_size s1 then with_size s1 (P + k) else s1) (fd - FD_BASE) (set_off d (P + k))))
      (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_tramp_sys_write + 0x30c))) (Z_to_bv 64 (bv_unsigned sp - 80)) gp tp t0 t1 t2
               buf (Z_to_bv 64 k) (Z_to_bv 64 (AddrPS.d_fbytes + P)) buf (Z_to_bv 64 c) a3 a4 a5 a6 a7
               (Z_to_bv 64 c) s3 s4
               (Z_to_bv 64 AddrPS.d_fabsent) (Z_to_bv 64 (AddrPS.d_fabsent + 24 * (fd - 3) + 104)) (Z_to_bv 64 P)
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_memcpy) fc None m (seg_rom psegsS)).
Proof.
  intros until d. intros FIN DS HPr HK HPK K31 HC KL SRC SEPS SC ERR ST LO FR MI SEP1 SEP2 SEP3 s1.
  unfold INT64_MAX in HPK. unfold SYS_END, PLAN_TAB in SEPS, SEP2, SEP3.
  assert (HC1 : 1 <= c <= 1048576 - P /\ c <= k).
  { subst c. unfold zmin. destruct (1048576 - P <? k) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia. }
  pose proof (Mem.bytes_at_bound _ _ _ _ SRC) as SB0.
  pose proof SC as SCv. destruct SCv as (_ & _ & _ & CBY & (sj & CS) & WF).
  unfold FBYTES, SINK in CBY, CS.
  set (bj := map (Z_to_bv 8) (s_bytes s)) in CBY.
  destruct (rw_cells_CB_split2 psegsS m _ 1048576 bj (Z.to_nat P) (nat_1M_le P ltac:(lia)) CBY) as [CB1 CB23].
  pose proof (nat_1M_sub P c ltac:(lia) ltac:(lia) ltac:(lia)) as HC2.
  destruct (rw_cells_CB_split2 psegsS m _ (1048576 - Z.to_nat P) (skipn (Z.to_nat P) bj) (Z.to_nat c) HC2 CB23)
    as [CB2 CB3].
  pose proof (InitMem.bytes_at_slice psegsS m _ src 0 (Z.to_nat c) SRC ltac:(lia)) as SL.
  cbn [skipn Z.of_nat] in SL. rewrite Z.add_0_r in SL.
  rewrite <- (Z_to_bv_unsigned_id buf).
  eapply (memcpy_ZnPS _ m F fc) with (D := AddrPS.d_fbytes + P) (Sr := bv_unsigned buf) (n := c)
    (src := firstn (Z.to_nat c) src) (junk := firstn (Z.to_nat c) (skipn (Z.to_nat P) bj)).
  1-5: lia.
  1: exact SL.
  1: rewrite firstn_length_le; lia.
  1: refine (rwc_at _ _ _ _ _ _ CB2); lia.
  1: lia.
  1: exact MI.
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU' WM' MI' DC SB.
  fix_ret. lstep.
  rewrite Z_to_bv_unsigned_id.
   
  set (b' := upd_range (s_bytes s) P (firstn (Z.to_nat c) (map bv_unsigned src))).
  assert (FC : file_copy_in s P (map bv_unsigned src) k = with_bytes s b').
  { unfold file_copy_in, FILE_MAX. replace (P <? 1048576) with true by (symmetry; apply Z.ltb_lt; lia).
    rewrite <- HC. reflexivity. }
  unfold s1. rewrite FC.
  pose proof (sys_wf_copy_in s P (map bv_unsigned src) k WF (bytes_range src)) as WF'. rewrite FC in WF'.
   
  pose proof (magree_of_munch psegsS _ m m' MU' WM') as MG.
  pose proof (rw_cells_magree psegsS _ m m' _ _ MG CB1) as CB1'.
  specialize (CB1' ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
  pose proof (rw_cells_magree psegsS _ m m' _ _ MG CB3) as CB3'.
  specialize (CB3' ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
  pose proof (rwc_at _ _ _ (AddrPS.d_fbytes + P + Z.of_nat (Z.to_nat c)) _ (fb_addr2 P _ (proj1 HPr)) CB3') as CB3''.
  pose proof (rw_cells_CB_merge2 psegsS m' (AddrPS.d_fbytes + P) _ _ _ _ DC CB3'') as M23.
  pose proof (rwc_at _ _ _ (AddrPS.d_fabsent - 1052672 + Z.of_nat (Z.to_nat P)) _ (fb_addr P (proj1 HPr)) M23) as M23'.
  pose proof (rw_cells_CB_merge2 psegsS m' _ _ _ _ _ CB1' M23') as M.
  pose proof (nat_1M_add P c ltac:(lia) ltac:(lia) ltac:(lia)) as HPC.
  replace (Z.to_nat P + (Z.to_nat c + (1048576 - Z.to_nat P - Z.to_nat c)))%nat with 1048576%nat in M by lia.
  rewrite skipn_skipn in M.
  assert (LB' : length (s_bytes s) = 1048576%nat).
  { destruct WF as (LB & _). rewrite LB. unfold FILE_MAX. exact to_nat_1M. }
  replace (Z.to_nat c + Z.to_nat P)%nat with (Z.to_nat P + Z.to_nat c)%nat in M by lia.
  unfold bj in M.
  rewrite <- (copy_bytes_eq (s_bytes s) src P (Z.to_nat c) ltac:(lia) LB' HPC ltac:(lia)) in M.
  fold b' in M.
   
  pose proof (rw_cells_magree psegsS _ m m' _ _ MG CS) as CS'.
  specialize (CS' ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
  assert (SC' : sys_cells psegsS AddrPS.d_fabsent m' (with_bytes s b')).
  { refine (sys_cells_bytes_sink psegsS AddrPS.d_fabsent _ m m' s b' sj WF' MG _ SC M CS').
    intros x Hx Hb Hs. cbn [outside]. unfold FBYTES, SINK in Hb, Hs. split; [lia | exact I]. }
  assert (ERR' : rw_cells psegsS m' (errno_addr tp) [C4 errv]).
  { refine (rw_cells_magree psegsS _ m m' _ _ MG ERR _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact I]. }
  assert (FR' : rw_cells psegsS m' (bv_unsigned sp - 80)
                  [CB 8 fj; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra]).
  { refine (rw_cells_magree psegsS _ m m' _ _ MG FR _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact I]. }
  assert (ST' : stk psegsS m' lo (bv_unsigned sp - 80)).
  { eapply stk_transport_mrd; [exact ST | exact MU' | exact WM' |].
    intros x Hx. destruct (Z_lt_le_dec x (AddrPS.d_fbytes + P)) as [L1 | L1]; [left; cbn [outside]; split; [lia | exact I] |].
    destruct (Z_lt_le_dec x (AddrPS.d_fbytes + P + c)) as [L2 | L2].
    - right. apply (rw_cells_mrd m' _ _ x DC). cbn [cells_size csize]. lia.
    - left. cbn [outside]. split; [lia | exact I]. }
  assert (SRC' : bytes_at psegsS m' (bv_unsigned buf) src).
  { apply (bytes_at_transport psegsS _ m m' _ _ SRC MU'). cbn [disjoint_from]. split; [lia | exact I]. }
  eapply evt_mono.
  - eapply write_at_314 with (src := src) (fj := fj) (s := with_bytes s b') (j := c).
    1: exact FIN.
    1: exact DS.
    1: lia.
    1: lia.
    1: unfold INT64_MAX; lia.
    1: exact K31.
    1: exact KL.
    1: exact SRC'.
    1: unfold PLAN_TAB, SYS_END; exact SEPS.
    1: exact SC'.
    1: exact ERR'.
    1: exact ST'.
    1: exact LO.
    1: exact FR'.
    1: exact MI'.
    1: exact SEP1.
    1: unfold PLAN_TAB, SYS_END; exact SEP2.
    1: unfold PLAN_TAB, SYS_END; exact SEP3.
  - intros ms' HP. unfold tramp_sys_write_post in HP |- *.
    destruct HP as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m'' &
                    EQ & MU'' & WM'' & MI'' & ST'' & SC'' & ER'').
    exists t0'', t1'', t2'', a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', m''.
    split; [exact EQ |]. split.
    { refine (munch_trans _ _ _ _ (munch_weaken _ _ m m' _ MU') MU'').
      intros x Hx. cbn [outside] in Hx |- *. unfold PLAN_TAB, SYS_END in Hx. split; [lia | exact I]. }
    split; [exact (wmono_trans psegsS _ _ _ WM' WM'') |].
    exact (conj MI'' (conj ST'' (conj SC'' ER''))).
Qed.

Lemma shiftr20_eq : forall P, 0 <= P -> Z.shiftr P 20 = 0 -> P < 1048576.
Proof.
  intros P HP H. rewrite Z.shiftr_div_pow2 in H by lia. change (2 ^ 20) with 1048576 in H.
  Z.div_mod_to_equations. lia.
Qed.

Lemma shiftr20_ne : forall P, 0 <= P -> Z.shiftr P 20 <> 0 -> 1048576 <= P.
Proof.
  intros P HP H. rewrite Z.shiftr_div_pow2 in H by lia. change (2 ^ 20) with 1048576 in H.
  destruct (Z_lt_le_dec P 1048576) as [L | L]; [| exact L]. exfalso. apply H. apply Z.div_small. lia.
Qed.

 
Lemma write_copy : forall ra sp gp tp t0 t1 t2 s2 s3 s4 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 ra'
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd k P lo : Z)
    (fj src : list byte) (s0o s1o s2o s3o s4o s5o s6o s7o : word) (d : desc),
  3 <= fd < 67 -> fd_slot s (fd - 3) = d ->
  0 <= P -> 1 <= k -> P + k <= INT64_MAX -> k < 2 ^ 31 -> k <= Z.of_nat (length src) ->
  bytes_at psegsS m (bv_unsigned buf) src ->
  (bv_unsigned buf + Z.of_nat (length src) <= PLAN_TAB AddrPS.d_fabsent \/ SYS_END AddrPS.d_fabsent <= bv_unsigned buf)%Z ->
  sys_cells psegsS AddrPS.d_fabsent m s ->
  rw_cells psegsS m (errno_addr tp) [C4 errv] ->
  stk psegsS m lo (bv_unsigned sp - 80) -> (lo <= bv_unsigned sp - 80)%Z ->
  rw_cells psegsS m (bv_unsigned sp - 80) [CB 8 fj; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrPS.d_fabsent <= bv_unsigned sp - 80 \/ bv_unsigned sp <= PLAN_TAB AddrPS.d_fabsent)%Z ->
  (SYS_END AddrPS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrPS.d_fabsent)%Z ->
  let s1 := file_copy_in s P (map bv_unsigned src) k in
  evt psegsS (tramp_sys_write_post psegsS AddrPS.d_fabsent ra sp gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 F fc lo m
                k (bv_unsigned errv)
                (set_slot (if P + k >? s_size s1 then with_size s1 (P + k) else s1) (fd - FD_BASE) (set_off d (P + k))))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp - 80)) gp tp t0 t1 t2 buf (Z_to_bv 64 k) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
               (Z_to_bv 64 AddrPS.d_fabsent) (Z_to_bv 64 (AddrPS.d_fabsent + 24 * (fd - 3) + 104)) (Z_to_bv 64 P)
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrPS.f_tramp_sys_write + 0x2dc))) fc None m (seg_rom psegsS)).
Proof.
  intros until d. intros FIN DS HP0 HK HPK K31 KL SRC SEPS SC ERR ST LO FR MI SEP1 SEP2 SEP3 s1.
  unfold INT64_MAX in HPK.
  lstep. lstep. if_cases KB; zify_cond KB.
  -  
    apply shiftr20_ne in KB; [| exact HP0].
    assert (FC : s1 = s) by (unfold s1, file_copy_in, FILE_MAX; replace (P <? 1048576) with false by (symmetry; apply Z.ltb_ge; lia);
                             reflexivity).
    rewrite FC. clear FC.
    lstep.
    eapply write_at_314 with (src := src) (fj := fj) (s := s) (j := 0).
    1: exact FIN.
    1: exact DS.
    1-2: lia.
    1: unfold INT64_MAX; lia.
    1: exact K31.
    1: exact KL.
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
  -  
    apply shiftr20_eq in KB; [| exact HP0].
    lstep. lstep. lstep. if_cases KM; zify_cond KM.
    +  
      try rewrite (land_ones_id (1048576 - P) ltac:(lia)) in KM.
      lstep. lstep. lstep. lstep. lstep. lstep.
      eapply write_at_mc with (src := src) (fj := fj) (c := 1048576 - P).
      1: exact FIN.
      1: exact DS.
      1-2: lia.
      1: unfold INT64_MAX; lia.
      1: exact K31.
      1: unfold zmin; replace (1048576 - P <? k) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity.
      1: exact KL.
      1: exact SRC.
      1: exact SEPS.
      1: exact SC.
      1: exact ERR.
      1: exact ST.
      1: exact LO.
      1: exact FR.
      1: exact MI.
      1: exact SEP1.
      1: exact SEP2.
      1: exact SEP3.
    +  
      try rewrite (land_ones_id (1048576 - P) ltac:(lia)) in KM.
      lstep. lstep. lstep. lstep. lstep. lstep. lstep.
      eapply write_at_mc with (src := src) (fj := fj) (c := k).
      1: exact FIN.
      1: exact DS.
      1-2: lia.
      1: unfold INT64_MAX; lia.
      1: exact K31.
      1: unfold zmin; replace (1048576 - P <? k) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity.
      1: exact KL.
      1: exact SRC.
      1: exact SEPS.
      1: exact SC.
      1: exact ERR.
      1: exact ST.
      1: exact LO.
      1: exact FR.
      1: exact MI.
      1: exact SEP1.
      1: exact SEP2.
      1: exact SEP3.
Qed.

 
 
Definition cls6_core (en : Z) : Z :=
  Z.land
    (Z.land
       (en +
        bv_swrap 32
          (Z.land (Z.shiftl (Z.shiftr (Z.land (Z.land (Z.land en 18446744073709551615) 255 * 171) 18446744073709551615) 10) 1)
             18446744073709551615 -
           Z.land (Z.shiftl (Z.shiftr (Z.land (Z.land (Z.land en 18446744073709551615) 255 * 171) 18446744073709551615) 10) 3)
             18446744073709551615))
       18446744073709551615)
    255.

Lemma cls6_ok : forall en, 0 <= en < 256 -> cls6_core en = en mod 6.
Proof.
  assert (H : forallb (fun x => Z.eqb (cls6_core (Z.of_nat x)) (Z.of_nat x mod 6)) (seq 0 256) = true)
    by (vm_compute; reflexivity).
  intros en Hen. rewrite forallb_forall in H. specialize (H (Z.to_nat en) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in H by lia. apply Z.eqb_eq. exact H.
Qed.

 
Definition cls6_core2 (en : Z) : Z :=
  Z.land
    (Z.land
       (en +
        bv_swrap 32
          (Z.land (Z.shiftl (Z.shiftr (Z.land (Z.land en 255 * 171) 18446744073709551615) 10) 1) 18446744073709551615 -
           Z.land (Z.shiftl (Z.shiftr (Z.land (Z.land en 255 * 171) 18446744073709551615) 10) 3) 18446744073709551615))
       18446744073709551615)
    255.

Lemma cls6_ok2 : forall en, 0 <= en < 256 -> cls6_core2 en = en mod 6.
Proof.
  assert (H : forallb (fun x => Z.eqb (cls6_core2 (Z.of_nat x)) (Z.of_nat x mod 6)) (seq 0 256) = true)
    by (vm_compute; reflexivity).
  intros en Hen. rewrite forallb_forall in H. specialize (H (Z.to_nat en) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in H by lia. apply Z.eqb_eq. exact H.
Qed.

Lemma bv_signed_byte : forall x, 0 <= x < 256 -> bv_signed (Z_to_bv 64 x) = x.
Proof.
  assert (H : forallb (fun x => Z.eqb (bv_signed (Z_to_bv 64 (Z.of_nat x))) (Z.of_nat x)) (seq 0 256) = true)
    by (vm_compute; reflexivity).
  intros x Hx. rewrite forallb_forall in H. specialize (H (Z.to_nat x) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in H by lia. apply Z.eqb_eq. exact H.
Qed.

 
Lemma lxor_max63 : forall p, 0 <= p <= 9223372036854775807 -> Z.lxor p 9223372036854775807 = 9223372036854775807 - p.
Proof.
  intros p Hp. change 9223372036854775807 with (Z.ones 63) in *.
  assert (H0 : Z.ldiff p (Z.ones 63) = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.ldiff_spec, Z.bits_0.
    destruct (Z_lt_le_dec i 63) as [L | L].
    - rewrite Z.ones_spec_low by lia. apply andb_false_r.
    - destruct (Z.eq_dec p 0) as [E | E]; [subst p; rewrite Z.testbit_0_l; reflexivity |].
      rewrite Z.bits_above_log2; [reflexivity | lia |].
      apply (proj1 (Z.log2_lt_pow2 p i ltac:(lia))).
      apply Z.lt_le_trans with (2 ^ 63); [rewrite Z.ones_equiv in Hp; lia | apply Z.pow_le_mono_r; lia]. }
  assert (H1 : Z.lxor (Z.ones 63) p = Z.ldiff (Z.ones 63) p).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.lxor_spec, Z.ldiff_spec.
    assert (Hb := f_equal (fun x => Z.testbit x i) H0). cbn beta in Hb. rewrite Z.ldiff_spec, Z.bits_0 in Hb.
    destruct (Z.testbit (Z.ones 63) i), (Z.testbit p i); cbn in *; congruence. }
  rewrite Z.lxor_comm, H1. symmetry. apply Z.sub_nocarry_ldiff. exact H0.
Qed.

 
Definition write_rest_P (X : sysS -> Z -> Z -> bool -> Z -> Prop) : Prop :=
  forall ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5o s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd n en lo : Z)
    (src fj : list byte),
  X s fd n (bv_unsigned buf =? 0) en ->
  sys_cells psegsS AddrPS.d_fabsent m s ->
  rw_cells psegsS m (errno_addr tp) [C4 errv] ->
  stk psegsS m lo (bv_unsigned sp - 80) -> (lo <= bv_unsigned sp - 80)%Z ->
  rw_cells psegsS m (bv_unsigned sp - 80) [CB 8 fj; C8 s7; C8 s6; C8 s5o; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0o; C8 ra] ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a1 = Z_to_bv 64 en -> (en = -1 \/ 0 <= en < 256)%Z ->
  a2 = Z_to_bv 64 n -> (0 <= n < 2 ^ 64)%Z ->
  (bv_unsigned buf <> 0%Z -> bytes_at psegsS m (bv_unsigned buf) src /\ length src = Z.to_nat (write_src_len n)) ->
  mem_inv psegsS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrPS.d_fabsent <= bv_unsigned sp - 80 \/ bv_unsigned sp <= PLAN_TAB AddrPS.d_fabsent)%Z ->
  (SYS_END AddrPS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrPS.d_fabsent)%Z ->
  (bv_unsigned buf <> 0%Z ->
     (bv_unsigned buf + write_src_len n <= PLAN_TAB AddrPS.d_fabsent \/ SYS_END AddrPS.d_fabsent <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + write_src_len n <= bv_unsigned sp - 80 \/ bv_unsigned sp <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + write_src_len n <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z) ->
  (164 <= bv_unsigned tp)%Z ->
  let '(r, e', s') := write_body s (bv_unsigned errv) fd (map bv_unsigned src) n (bv_unsigned buf =? 0) en in
  evt psegsS (tramp_sys_write_post psegsS AddrPS.d_fabsent ra sp gp tp s0o s1 s2 s3 s4 s5o s6 s7 s8 s9 s10 s11 F fc lo m
                r e' s')
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 80)) gp tp t0 t1 t2 buf s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
               (Z_to_bv 64 AddrPS.d_fabsent) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrPS.f_tramp_sys_write + 0x78))) fc None m (seg_rom psegsS)).

 
Definition wopen (s : sysS) (fd : Z) : Prop :=
  3 <= fd < 67 /\ d_used (fd_slot s (fd - 3)) <> 0 /\ d_acc (fd_slot s (fd - 3)) <> 0.

Lemma sx32_zero : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> bv_unsigned (sx32 (Z_to_bv 64 x)) = 0 -> x = 0.
Proof.
  intros x Hx K. rewrite sx32_small in K by lia. rewrite unsigned_lit_wrap in K.
  change (2 ^ 64) with 18446744073709551616 in K. Z.div_mod_to_equations. lia.
Qed.

Lemma rw_ov_land : forall a b, rw_overflows a b = (2 ^ 63 <=? Z.land (a + b) 18446744073709551615).
Proof.
  intros a b. unfold rw_overflows, s64, m64. cbv zeta. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. rewrite <- Z.add_mod by lia.
  pose proof (Z.mod_pos_bound (a + b) (2 ^ 64) ltac:(lia)).
  destruct (Z.ltb_spec ((a + b) mod 2 ^ 64) (2 ^ 63)); destruct (Z.leb_spec (2 ^ 63) ((a + b) mod 2 ^ 64));
    first [apply Z.ltb_ge; lia | apply Z.ltb_lt; lia | exfalso; lia].
Qed.

Lemma land_en_neg' : forall en, (en = -1 \/ 0 <= en < 256) ->
  (9223372036854775808 <= Z.land en 18446744073709551615 <-> en < 0).
Proof.
  intros en [-> | H].
  - change (Z.land (-1) 18446744073709551615) with 18446744073709551615. lia.
  - rewrite (land_ones_id en ltac:(lia)). lia.
Qed.

 
Lemma le4_bytes_explicit : forall x, Mem.le4 (Z_to_bv 64 x) =
  [Z_to_bv 8 (x mod 256); Z_to_bv 8 ((x / 256) mod 256); Z_to_bv 8 ((x / 65536) mod 256); Z_to_bv 8 ((x / 16777216) mod 256)].
Proof.
  intros x. apply StrFun.le4_of_mod32; [reflexivity |].
  cbn [map Bytes.le_val]. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 8) with 256. change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ 32) with 4294967296.
  rewrite !Z.mod_mod by lia. Z.div_mod_to_equations. lia.
Qed.

Lemma land_bit_div : forall x k, 0 <= k -> (Z.land x (2 ^ k) =? 0) = negb (Z.testbit x k).
Proof.
  intros x k Hk. destruct (Z.testbit x k) eqn:E; cbn.
  - apply Z.eqb_neq. intro H. assert (T := f_equal (fun y => Z.testbit y k) H). cbn beta in T.
    rewrite Z.land_spec, Z.pow2_bits_true, E, Z.bits_0 in T by lia. discriminate T.
  - apply Z.eqb_eq. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.eq_dec i k) as [-> | Ne]; [rewrite E; reflexivity |].
    rewrite Z.pow2_bits_false by lia. apply andb_false_r.
Qed.

Lemma nonblock_byte : forall dst, (Z.land ((dst / 256) mod 256) 8 =? 0) = (Z.land dst O_NONBLOCK =? 0).
Proof.
  intros dst. unfold O_NONBLOCK. change 8 with (2 ^ 3). change 2048 with (2 ^ 11). change 256 with (2 ^ 8).
  rewrite !land_bit_div by lia. f_equal.
  rewrite Z.mod_pow2_bits_low by lia. rewrite Z.div_pow2_bits by lia. reflexivity.
Qed.

 
Lemma cd_status_split : forall segs m A du da dst dcx doff,
  rw_cells segs m A [C4 (Z_to_bv 64 du); C4 (Z_to_bv 64 da); C4 (Z_to_bv 64 dst); C4 (Z_to_bv 64 dcx); C8 (Z_to_bv 64 doff)] ->
  rw_cells segs m A [C4 (Z_to_bv 64 du); C4 (Z_to_bv 64 da); C1 (Z_to_bv 8 (dst mod 256)); C1 (Z_to_bv 8 ((dst / 256) mod 256));
                     C1 (Z_to_bv 8 ((dst / 65536) mod 256)); C1 (Z_to_bv 8 ((dst / 16777216) mod 256));
                     C4 (Z_to_bv 64 dcx); C8 (Z_to_bv 64 doff)].
Proof.
  intros segs m A du da dst dcx doff R. refine (rw_cells_same_bytes segs m A _ _ _ _ _ R).
  - cbn. tauto.
  - cbn [cells_bytes cbytes]. rewrite (le4_bytes_explicit dst). reflexivity.
  - reflexivity.
Qed.

Lemma unsigned_byte_mod : forall y, bv_unsigned (Z_to_bv 8 (y mod 256)) = y mod 256.
Proof.
  intros y. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. apply Z.mod_mod. lia.
Qed.

 
Definition write_go (s : sysS) (e fd : Z) (src : list Z) (bn : bool) (en : Z) (d : desc) (pos w : Z) : Z * Z * sysS :=
  let cls := entry_class K_WRITE en in
  if bn then (-1, EFAULT, s)
  else
    let fin (k : Z) :=
      let s1 := file_copy_in s pos src k in
      let s2 := if pos + k >? s_size s1 then with_size s1 (pos + k) else s1 in
      (k, e, set_slot s2 (fd - FD_BASE) (set_off d (pos + k))) in
    if cls =? 1 then fin (if w >=? 2 then short_count w (entry_arg K_WRITE en) else w)
    else if cls =? 2 then (-1, ENOSPC, s)
    else if cls =? 3 then (-1, EIO, s)
    else if cls =? 4 then (-1, EINTR, s)
    else if (cls =? 5) && nonblock d then (-1, EAGAIN, s)
    else fin w.

Definition write_pos (s : sysS) (d : desc) : Z :=
  if negb (Z.land (d_status d) O_APPEND =? 0) then s_size s else m64 (d_off d).

Definition write_w (n pos : Z) : Z :=
  let w := if n <? MAX_RW_COUNT then n else MAX_RW_COUNT in
  if w >? INT64_MAX - pos then INT64_MAX - pos else w.

Lemma write_body_go : forall s e fd src n bn en d,
  desc_of s fd = Some d -> d_acc d <> O_RDONLY -> 0 < n <= SSIZE_MAX -> rw_overflows (d_off d) n = false ->
  write_pos s d < INT64_MAX ->
  write_body s e fd src n bn en = write_go s e fd src bn en d (write_pos s d) (write_w n (write_pos s d)).
Proof.
  intros s e fd src n bn en d DS DA HN OV HP. unfold write_body. rewrite DS.
  replace (d_acc d =? O_RDONLY) with false by (symmetry; apply Z.eqb_neq; exact DA).
  replace (n >? SSIZE_MAX) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
  rewrite OV. replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  unfold write_pos in HP. replace ((if negb (Z.land (d_status d) O_APPEND =? 0) then s_size s else m64 (d_off d)) >=? INT64_MAX)
    with false by (symmetry; rewrite Z.geb_leb; apply Z.leb_gt; exact HP).
  reflexivity.
Qed.
