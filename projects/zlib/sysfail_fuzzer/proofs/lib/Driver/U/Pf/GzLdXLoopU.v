(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzReadFacts GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdXPreU GzLdModelU GzLdBytesU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzqLeafPfU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require StrErrorStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdTailU.
Import ListNotations.
Open Scope Z_scope.

Local Lemma skipn_firstn_app : forall (A : Type) (n m : nat) (l : list A), (n <= m)%nat ->
  skipn n (firstn m l) ++ skipn m l = skipn n l.
Proof.
  intros A n. induction n as [|n IH]; intros m l H.
  - cbn [skipn]. apply firstn_skipn.
  - destruct m as [|m]; [lia|]. destruct l as [|x l]; [reflexivity|].
    cbn [firstn skipn]. apply IH. lia.
Qed.



Local Lemma stk_munch_cell : forall (m m' : word -> option byte) (lo hi a : Z) (v : word), 0 <= lo -> hi <= 2 ^ 64 ->
  stk psegsUS m lo hi -> munch [(a, a + 4)] m m' -> wmono psegsUS m m' -> rw_cells psegsUS m' a [C4 v] ->
  stk psegsUS m' lo hi.
Proof.
  intros m m' lo hi a v L0 H64 ST MU WM C.
  destruct ST as (S0 & S1 & ST). split; [exact S0|]. split; [exact S1|]. intros x Hx.
  destruct (Z_lt_le_dec x a) as [X1|X1]; [| destruct (Z_lt_le_dec x (a + 4)) as [X2|X2]].
  2: { pose proof (Frame.stk_of_rw_cells psegsUS m' a [C4 v] C) as S. destruct S as (_ & _ & S).
       cbn [cells_size csize] in S. apply S. lia. }
  all: assert (E : m' (wa x) = m (wa x)) by (apply MU; rewrite wa_unsigned by lia; cbn [Frame.outside];
                                             split; [lia | exact I]).
  all: destruct (ST x Hx) as [W1 [b1 R1]]; split; [apply WM; exact W1 | exists b1; unfold mrd in *; rewrite E; exact R1].
Qed.

Local Lemma short_count_ge : forall m arg, 2 <= m -> 1 <= SysState.short_count m arg.
Proof.
  intros m arg H. unfold SysState.short_count. cbv zeta.
  destruct (_ <? 1) eqn:E1; destruct (_ >? m - 1) eqn:E2; rewrite ?Z.ltb_lt, ?Z.ltb_ge in E1;
    rewrite ?Z.gtb_ltb, ?Z.ltb_lt, ?Z.ltb_ge in E2; lia.
Qed.

 
Lemma sys_read_ranges : forall (s : SysState.sysS) (e fd n : Z), 0 <= e < 2 ^ 31 -> 0 <= n ->
  let '(r, e', bs, s') := SysState.sys_read s e fd n false in
  0 <= e' < 2 ^ 31 /\ (r = -1 \/ 0 <= r <= n).
Proof.
  intros s e fd n HE HN. unfold SysState.sys_read.
  destruct (SysState.tick s SysState.K_READ) as [en s1].
  destruct (SysState.desc_of s1 fd) as [d|];
    [| unfold SysState.EBADF; split; [lia | left; reflexivity]].
  cbv zeta.
  unfold SysState.EBADF, SysState.EFAULT, SysState.EINVAL, SysState.EIO, SysState.EINTR, SysState.EAGAIN,
    SysState.MAX_RW_COUNT, SysState.SSIZE_MAX.
  repeat match goal with
         | |- context [if ?b then _ else _] => destruct b eqn:?
         end;
    cbn [fst snd]; try (split; [lia | left; reflexivity]); try (split; [lia | right; lia]);
    try (match goal with |- context [SysState.short_count ?M ?A] =>
           pose proof (GzReadFacts.short_count_le M A); pose proof (short_count_ge M A) end);
    repeat match goal with
           | H : context [if ?b then _ else _] |- _ => destruct b eqn:?
           end;
    rewrite ?Bool.andb_true_iff, ?Bool.andb_false_iff in *;
    rewrite ?Z.gtb_ltb, ?Z.geb_leb in *; rewrite ?Z.ltb_lt, ?Z.ltb_ge, ?Z.leb_le, ?Z.leb_gt, ?Z.eqb_eq, ?Z.eqb_neq in *;
    (split; [lia | right; lia]).
Qed.

 
Lemma rw_cells_rebytesL :forall m A cs cs', rw_cells psegsUS m A cs -> cells_wf cs' ->
  cells_bytes cs' = cells_bytes cs -> rw_cells psegsUS m A cs'.
Proof.
  intros m A cs cs' [[Hw Hb] Hwr] Hw' Heq. split; [split; [exact Hw'| rewrite Heq; exact Hb]|].
  rewrite <- (cells_bytes_length cs') by exact Hw'. rewrite Heq, (cells_bytes_length cs Hw). exact Hwr.
Qed.
Lemma rw_cells_split2L :forall m A cs1 cs2, rw_cells psegsUS m A (cs1 ++ cs2) ->
  rw_cells psegsUS m A cs1 /\ rw_cells psegsUS m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2 [[Hwf Hb] Hw]. apply cells_wf_app in Hwf. destruct Hwf as [W1 W2].
  rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb. destruct Hb as [B1 B2].
  rewrite (cells_bytes_length cs1 W1) in B2.
  rewrite cells_size_app, Nat2Z.inj_add in Hw. destruct Hw as (Hw0 & Hw1 & Hw2).
  split; (split; [split; assumption|]); unfold wr_at; (split; [lia|]); (split; [lia|]); intros i Hi.
  - apply Hw2. lia.
  - replace (A + Z.of_nat (cells_size cs1) + i) with (A + (Z.of_nat (cells_size cs1) + i)) by lia. apply Hw2. lia.
Qed.
Lemma rw_cells_join2L :forall m A cs1 cs2, rw_cells psegsUS m A cs1 ->
  rw_cells psegsUS m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells psegsUS m A (cs1 ++ cs2).
Proof.
  intros m A cs1 cs2 [[W1 B1] (Ha0 & Ha1 & Ha2)] [[W2 B2] (Hb0 & Hb1 & Hb2)].
  split; [split|].
  - apply cells_wf_app. split; assumption.
  - rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite (cells_bytes_length cs1 W1). exact B2.
  - rewrite cells_size_app, Nat2Z.inj_add. unfold wr_at. split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z.lt_ge_cases i (Z.of_nat (cells_size cs1))) as [L|L]; [apply Ha2; lia|].
    replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply Hb2. lia.
Qed.

 
Definition apartL (a1 e1 a2 e2 : Z) : Prop := e1 <= a2 \/ e2 <= a1.

Section Loop.
  Hypothesis READ : TrampSysStmtSU.tramp_sys_readSU_stmt.
  Variables (F : bvmap 5 word) (fc : bv 32).
   
  Variables (x2 x3 x4 x19 x22 x23 x24 x25 x26 x27 : word).
  Variables (p hv b len lo : Z) (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte).
   
  Variables (r1 r8 r9 r18 r19 r20 r21 : word).
  

  Variable junk0 : list byte.
  Local Notation spc := (bv_unsigned x2).
  Local Notation PT := (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent).
  Local Notation SE := (TrampSysStmt.SYS_END AddrUS.d_fabsent).
  Local Notation EA := (bv_unsigned x4 + -164).
  Hypothesis G_fd : - 2 ^ 31 <= gz_fd g < 2 ^ 31.
  Hypothesis G_p : 0 < p.
  Hypothesis G_plo : p + 248 <= lo.
  Hypothesis G_lo : lo <= spc - 48.
  Hypothesis G_sp : spc + 64 < 2 ^ 64.
  Hypothesis G_tp : 164 <= bv_unsigned x4.
  Hypothesis G_len : 0 <= len < 2 ^ 32.
  Hypothesis G_l19 : bv_unsigned x19 mod 4294967296 = len.
  Hypothesis G_x19 : x19 = Mem.sx32 x19.
  Hypothesis G_b : 0 < b.
  Hypothesis G_bl : b + len < 2 ^ 64.
  Hypothesis G_hv : 0 <= hv.
  Hypothesis G_hv64 : hv + 4 < 2 ^ 64.
  

  

  Hypothesis A_hp : apartL hv (hv + 4) (p + 4) (p + 248).
  Hypothesis A_hu : apartL hv (hv + 4) b (b + len).
  Hypothesis A_he : apartL hv (hv + 4) EA (EA + 4).
  

  Hypothesis A_hr : apartL hv (hv + 4) (spc - 48) (spc + 64).
  Hypothesis A_hs : apartL hv (hv + 4) PT SE.
  Hypothesis A_up : apartL b (b + len) p (p + 248).
  Hypothesis A_ue : apartL b (b + len) EA (EA + 4).
  Hypothesis A_ur : apartL b (b + len) lo (spc + 64).
  Hypothesis A_us : apartL b (b + len) PT SE.
  Hypothesis A_ep : apartL EA (EA + 4) p (p + 248).
  Hypothesis A_er : apartL EA (EA + 4) lo (spc + 64).
  Hypothesis A_es : apartL EA (EA + 4) PT SE.
  Hypothesis A_ps : apartL p (p + 248) PT SE.
  Hypothesis A_rs : apartL PT SE lo (spc + 64).

   
  Definition linv (gs : gzst) (m : word -> option byte) (s : SysState.sysS) (e : Z) (acc : list Z) : Prop :=
    TrampSysStmt.sys_cells psegsUS AddrUS.d_fabsent m s /\ SysState.sys_wf s
    /\ rw_cells psegsUS m EA [C4 (Z_to_bv 64 e)] /\ 0 <= e < 2 ^ 31
    /\ stk psegsUS m lo spc /\ mem_inv psegsUS m
    /\ rw_cells psegsUS m (p + 4) (GzLdXPreU.gz_cells_t gs pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
    /\ rw_cells psegsUS m hv [C4 (Z_to_bv 64 (bv_swrap 32 (Z.of_nat (length acc))))]
    /\ Z.of_nat (length acc) <= len
    /\ rw_cells psegsUS m b [CB (length acc) (map (Z_to_bv 8) acc)]
    /\ rw_cells psegsUS m (b + Z.of_nat (length acc))
         [CB (Z.to_nat (len - Z.of_nat (length acc))) (skipn (length acc) junk0)]
    /\ (exists j1, rw_cells psegsUS m spc [CB 8 j1; C8 r21; C8 r20; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1]).

   
  Definition linvE (efx : Z) (gs : gzst) (m : word -> option byte) (s : SysState.sysS) (e : Z) (acc : list Z) : Prop :=
    TrampSysStmt.sys_cells psegsUS AddrUS.d_fabsent m s /\ SysState.sys_wf s
    /\ rw_cells psegsUS m EA [C4 (Z_to_bv 64 e)] /\ 0 <= e < 2 ^ 31
    /\ stk psegsUS m lo spc /\ mem_inv psegsUS m
    /\ rw_cells psegsUS m (p + 4) (GzLdXPreU.gz_cells_t gs pa ma ia oa nx st jk hw efx rs fn ni no ao pad1 pad2 zr1 zr2)
    /\ rw_cells psegsUS m hv [C4 (Z_to_bv 64 (bv_swrap 32 (Z.of_nat (length acc))))]
    /\ Z.of_nat (length acc) <= len
    /\ rw_cells psegsUS m b [CB (length acc) (map (Z_to_bv 8) acc)]
    /\ rw_cells psegsUS m (b + Z.of_nat (length acc))
         [CB (Z.to_nat (len - Z.of_nat (length acc))) (skipn (length acc) junk0)]
    /\ (exists j1, rw_cells psegsUS m spc [CB 8 j1; C8 r21; C8 r20; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1]).

  Lemma linvE_ef : forall gs m s e acc, linv gs m s e acc -> linvE ef gs m s e acc.
  Proof. intros gs m s e acc H. exact H. Qed.

   
  Definition WALL : list (Z * Z) :=
    [(spc - 48, spc); (PT, SE); (b, b + len); (EA, EA + 4); (hv, hv + 4); (p + 88, p + 92)].

   
  Definition lstate (pc : Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : word -> option byte)
      : machine_state :=
    MS (mkR ra x2 x3 x4 t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 hv) a0 a1 a2 a3 a4 a5 a6 a7
            (Z_to_bv 64 EA) x19 (Z_to_bv 64 b) (Z_to_bv 64 (Z.b2z (0 <? b))) x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
       F (Z_to_bv 64 pc) fc None m (seg_rom psegsUS).

   
  Lemma gz_load_turn : forall (Q : machine_state -> Prop) (m : word -> option byte) (s : SysState.sysS) (e : Z)
      (acc : list Z) (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    linv g m s e acc ->
    let get := Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX in
    let '(((r, e'), bs), s') := SysState.sys_read s e (gz_fd g) get false in
    (forall m' (ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       munch WALL m m' -> wmono psegsUS m m' ->
       (0 < r -> Z.of_nat (length acc) + r < len -> linv g m' s' e' (acc ++ bs) ->
          evt psegsUS Q (lstate (addr! (AddrUS.f_gz_load + 0x64)) ra' t0' t1' t2'
                           (Z_to_bv 64 (bv_swrap 32 (Z.of_nat (length (acc ++ bs))))) a1' a2' a3' a4' a5' a6' a7'
                           t3' t4' t5' t6' m'))
       /\ (0 < r -> len <= Z.of_nat (length acc) + r -> linv g m' s' e' (acc ++ bs) ->
          evt psegsUS Q (lstate (addr! (AddrUS.f_gz_load + 0x104)) ra' t0' t1' t2' (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6'
                           a7' t3' t4' t5' t6' m'))
       /\ (r = 0 -> linvE (if gz_rd g then ef else 1) (gz_set_eof 1 g) m' s' e' acc ->
          evt psegsUS Q (lstate (addr! (AddrUS.f_gz_load + 0x104)) ra' t0' t1' t2' (Z_to_bv 64 0) (Z_to_bv 64 1) a2' a3'
                           a4' a5' a6' a7' t3' t4' t5' t6' m'))
       /\ (r < 0 -> linv g m' s' e' acc ->
          evt psegsUS Q (lstate (addr! (AddrUS.f_gz_load + 0xcc)) ra' t0' t1' t2' (Z_to_bv 64 r) (Z_to_bv 64 r) a2' a3'
                           a4' a5' a6' a7' t3' t4' t5' t6' m'))) ->
    evt psegsUS Q (lstate (addr! (AddrUS.f_gz_load + 0x64)) ra t0 t1 t2
                    (Z_to_bv 64 (bv_swrap 32 (Z.of_nat (length acc)))) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m).
  Proof.
    intros Q m s e acc ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 INV get.
    destruct INV as (SC & WF & EC & ER & ST & MI & HC & HH & HL & PF & SF & (j1 & FR)).
    remember (skipn (length acc) junk0) as junk eqn:EJ in SF.
    set (h := Z.of_nat (length acc)) in *.
    assert (GET : 0 <= get <= 1073741824 /\ get <= len - h) by (subst get; unfold GzReadM.GZ_LOAD_MAX; lia).
    pose proof (sys_read_ranges s e (gz_fd g) get ER ltac:(lia)) as RR.
    pose proof (GzReadFacts.sys_read_len s e (gz_fd g) get false ltac:(lia)) as RL.
    pose proof (GzReadFacts.sys_read_ret_len s e (gz_fd g) get false WF) as RRL.
    pose proof (SysStateBody.sys_read_wf s e (gz_fd g) get false WF ltac:(lia)) as WF'.
    pose proof (GzLdBytesU.sys_read_nonpos_nil s e (gz_fd g) get false ltac:(lia)) as NIL.
    destruct (SysState.sys_read s e (gz_fd g) get false) as [[[r e'] bs] s'] eqn:SR.
    cbn [fst snd] in RL, WF', NIL. destruct RR as [ER' RR]. cbv beta iota in RRL.
    intros K.
    unfold lstate.
    eapply (GzLdXPreU.gz_load_call Q m F fc ra x2 x3 x4 t0 t1 t2 (Z_to_bv 64 hv) a1 a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 EA) x19 (Z_to_bv 64 b) x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 p h len b g
              pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HC G_fd G_l19 G_x19
              ltac:(rewrite unsigned_lit by lia; reflexivity) G_b ltac:(lia) ltac:(lia)).
    intros y11 y12 Hy11 Hy12. fold get in Hy12.
    assert (Y12 : y12 = Z_to_bv 64 get) by (apply bv_eq; rewrite unsigned_lit by lia; exact Hy12).
    subst y12.
     
    pose proof SF as [[SW _] _]. cbn [cells_wf cell_wf] in SW. destruct SW as [SWL _].
    assert (SPL : rw_cells psegsUS m (b + h) [CB (Z.to_nat get) (firstn (Z.to_nat get) junk);
                                            CB (Z.to_nat (len - h - get)) (skipn (Z.to_nat get) junk)]).
    { eapply rw_cells_rebytesL; [exact SF| |].
      - cbn [cells_wf cell_wf]. rewrite length_firstn, length_skipn.
        split; [clear - SWL GET HL; lia | split; [clear - SWL GET HL; lia | exact I]].
      - cbn [cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn. }
    apply (rw_cells_split2L m (b + h) [CB (Z.to_nat get) (firstn (Z.to_nat get) junk)]) in SPL.
    destruct SPL as [D1 D2].
    replace (b + h + Z.of_nat (cells_size [CB (Z.to_nat get) (firstn (Z.to_nat get) junk)])) with (b + h + get) in D2
      by (cbn [cells_size csize]; lia).
    assert (RDL : TrampSysStmt.read_dst_len get = get).
    { unfold TrampSysStmt.read_dst_len, SysState.SSIZE_MAX, SysState.zmin, SysState.MAX_RW_COUNT.
      destruct (get >? 2 ^ 63 - 1) eqn:E1; [rewrite Z.gtb_ltb, Z.ltb_lt in E1; lia |].
      destruct (get <? 2147479552) eqn:E2; [reflexivity | rewrite Z.ltb_ge in E2; lia]. }
    pose proof (READ (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x98))) x2 x3 x4 t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 hv)
                  (Z_to_bv 64 (gz_fd g)) y11 (Z_to_bv 64 get) a3 a4 a5 a6 a7 (Z_to_bv 64 EA) x19 (Z_to_bv 64 b)
                  (Z_to_bv 64 (Z.b2z (0 <? b))) x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 F fc m s (Z_to_bv 64 e)
                  (gz_fd g) get (firstn (Z.to_nat get) junk) lo SC EC ST) as R1.
    specialize (R1 ltac:(unfold TrampSysStmt.READ_DEPTH; lia) eq_refl G_fd eq_refl ltac:(lia)
                  ltac:(intros _; rewrite Hy11, RDL; exact D1) MI).
    specialize (R1 ltac:(clear - A_er G_lo; unfold apartL in A_er; unfold TrampSysStmt.READ_DEPTH; lia)
                   ltac:(clear - A_rs G_lo; unfold apartL in A_rs; unfold TrampSysStmt.READ_DEPTH; lia)
                   ltac:(clear - A_es; unfold apartL in A_es; lia)).
    specialize (R1 ltac:(intros _; rewrite Hy11, RDL; unfold TrampSysStmt.READ_DEPTH;
                         clear - A_us A_ur A_ue G_lo GET HL; unfold apartL in A_us, A_ur, A_ue; lia) G_tp).
    rewrite (unsigned_lit e) in R1 by lia.
    replace (bv_unsigned y11 =? 0) with false in R1 by (symmetry; apply Z.eqb_neq; lia).
    rewrite SR in R1. cbv beta iota in R1.
    eapply evt_cut; [exact R1 |].
    intros ms' POST. unfold TrampSysStmt.tramp_sys_read_post in POST.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MU1 &
                      WM1 & MI1 & ST1 & SC1 & EC1 & BUF1).
    rewrite (ret_pc_even (addr! (AddrUS.f_gz_load + 0x98))) by lia.
    rewrite Hy11, RDL in MU1, BUF1. unfold TrampSysStmt.READ_DEPTH in MU1.
    specialize (BUF1 ltac:(lia)).
     
    assert (HC1 : rw_cells psegsUS m1 (p + 4) (GzLdXPreU.gz_cells_t g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
    { pose proof (rw_cells_bound psegsUS _ _ _ HC) as [C0 C1]. unfold GzLdXPreU.gz_cells_t in C1.
      cbn [cells_size csize c4 c8] in C1.
      eapply rw_cells_transport; [exact HC | exact MU1 | exact WM1 |].
      unfold GzLdXPreU.gz_cells_t; cbn [disjoint_from cells_size csize c4 c8].
      clear - A_ps A_up A_ep G_plo G_lo GET HL C1; unfold apartL in A_ps, A_up, A_ep; lia. }
    assert (HH1 : rw_cells psegsUS m1 hv [C4 (Z_to_bv 64 (bv_swrap 32 h))]).
    { eapply rw_cells_transport; [exact HH | exact MU1 | exact WM1 |]. cbn [disjoint_from cells_size csize].
      clear - A_hr A_hs A_hu A_he G_lo GET HL; unfold apartL in A_hr, A_hs, A_hu, A_he; lia. }
    assert (PF1 : rw_cells psegsUS m1 b [CB (length acc) (map (Z_to_bv 8) acc)]).
    { eapply rw_cells_transport; [exact PF | exact MU1 | exact WM1 |]. cbn [disjoint_from cells_size csize].
      clear - A_ur A_us A_ue G_lo GET HL; unfold apartL in A_ur, A_us, A_ue; subst h; lia. }
    assert (D21 : rw_cells psegsUS m1 (b + h + get) [CB (Z.to_nat (len - h - get)) (skipn (Z.to_nat get) junk)]).
    { eapply rw_cells_transport; [exact D2 | exact MU1 | exact WM1 |]. cbn [disjoint_from cells_size csize].
      clear - A_ur A_us A_ue G_lo GET HL; unfold apartL in A_ur, A_us, A_ue; lia. }
    assert (FR1 : rw_cells psegsUS m1 spc [CB 8 j1; C8 r21; C8 r20; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1]).
    { eapply rw_cells_transport; [exact FR | exact MU1 | exact WM1 |]. cbn [disjoint_from cells_size csize].
      clear - A_rs A_ur A_er G_lo GET HL; unfold apartL in A_rs, A_ur, A_er; lia. }
     
    pose proof BUF1 as [[BW _] _]. cbn [cells_wf cell_wf] in BW. destruct BW as (BW1 & BW2 & _).
    pose proof D21 as [[DW _] _]. cbn [cells_wf cell_wf] in DW. destruct DW as [DW1 _].
    rewrite length_map in BW1. rewrite length_skipn, length_firstn in BW2.
    pose proof (rw_cells_join2L m1 (b + h) _ [CB (Z.to_nat (len - h - get)) (skipn (Z.to_nat get) junk)] BUF1) as J1.
    specialize (J1 ltac:(replace (b + h + Z.of_nat (cells_size
                  [CB (length bs) (map (Z_to_bv 8) bs);
                   CB (Z.to_nat get - length bs) (skipn (length bs) (firstn (Z.to_nat get) junk))]))
                  with (b + h + get) by (cbn [cells_size csize]; clear - RL GET; lia); exact D21)).
    cbn [app] in J1.
    set (jr := skipn (length bs) (firstn (Z.to_nat get) junk) ++ skipn (Z.to_nat get) junk) in *.
    assert (JRL : length jr = Z.to_nat (len - h - Z.of_nat (length bs))).
    { subst jr. rewrite length_app, !length_skipn, length_firstn.
      clear - SWL RL GET HL. lia. }
     
    assert (JRE : jr = skipn (length (acc ++ bs)) junk0).
    { subst jr. rewrite skipn_firstn_app by (clear - RL GET; lia).
      rewrite EJ, skipn_skipn, length_app, Nat.add_comm. reflexivity. }
    assert (SUFE : bs = [] -> map (Z_to_bv 8) bs ++ jr = skipn (length acc) junk0).
    { intros E. rewrite E. change (map (Z_to_bv 8) [] ++ jr) with jr. rewrite JRE, E, app_nil_r. reflexivity. }
    assert (SUF1 : rw_cells psegsUS m1 (b + h) [CB (Z.to_nat (len - h)) (map (Z_to_bv 8) bs ++ jr)]).
    { eapply rw_cells_rebytesL; [exact J1 | |].
      - cbn [cells_wf cell_wf]. rewrite length_app, length_map, JRL.
        split; [clear - RL GET HL; lia | exact I].
      - cbn [cells_bytes cbytes]. subst jr. rewrite !app_nil_r, ?app_assoc. reflexivity. }
    assert (NEW1 : rw_cells psegsUS m1 b [CB (length (acc ++ bs)) (map (Z_to_bv 8) (acc ++ bs));
                                        CB (Z.to_nat (len - Z.of_nat (length (acc ++ bs)))) jr]).
    { pose proof J1 as J1b.
      replace (b + h) with (b + Z.of_nat (cells_size [CB (length acc) (map (Z_to_bv 8) acc)])) in J1b
        by (cbn [cells_size csize]; subst h; lia).
      pose proof (rw_cells_join2L m1 b _ _ PF1 J1b) as J2. cbn [app] in J2.
      eapply rw_cells_rebytesL; [exact J2 | |].
      - cbn [cells_wf cell_wf]. rewrite length_map, length_app, JRL.
        split; [reflexivity | split; [subst h; clear - RL GET HL; lia | exact I]].
      - cbn [cells_bytes cbytes]. rewrite !app_nil_r, map_app, <- ?app_assoc. subst jr. rewrite <- ?app_assoc.
        reflexivity. }
    assert (H0h : 0 <= h) by (unfold h; lia).
    pose proof (rw_cells_split2L m1 b [CB (length (acc ++ bs)) (map (Z_to_bv 8) (acc ++ bs))]
                  [CB (Z.to_nat (len - Z.of_nat (length (acc ++ bs)))) jr] NEW1) as [P1 S1].
    replace (b + Z.of_nat (cells_size [CB (length (acc ++ bs)) (map (Z_to_bv 8) (acc ++ bs))]))
      with (b + Z.of_nat (length (acc ++ bs))) in S1 by (cbn [cells_size csize]; lia).
    assert (MU1W : munch WALL m m1).
    { eapply munch_weaken; [| exact MU1]. unfold sub_fp, WALL. cbn [outside]. intros a Ha.
      clear - Ha GET HL H0h. lia. }
    eapply (GzLdXPreU.gz_load_after Q m1 F fc (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x98))) x2 x3 x4 t0' t1' t2'
              a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 EA) x19 (Z_to_bv 64 b) (Z_to_bv 64 (Z.b2z (0 <? b)))
              x22 x23 x24 x25 x26 x27 t3' t4' t5' t6' p hv r h len g pa ma ia oa nx st jk hw ef rs fn ni no ao
              pad1 pad2 zr1 zr2 HC1 G_p ltac:(clear - A_hp; unfold apartL in A_hp; lia) HH1 G_hv G_hv64 G_l19
              G_x19 ltac:(clear - RR; lia) ltac:(unfold GzReadM.GZ_LOAD_MAX; clear - RR GET; lia) H0h
              ltac:(clear - RR GET HL H0h; lia) ltac:(clear - G_len; lia) MI1).
    -  
      intros m2 Hr Hlt MU2 WM2 MI2 HH2 HC2 y11'.
      specialize (RRL Hr).
      assert (LEN' : Z.of_nat (length (acc ++ bs)) = h + r) by (rewrite length_app, Nat2Z.inj_add, RRL; reflexivity).
      assert (MUW : munch WALL m m2).
      { eapply munch_trans; [exact MU1W |]. eapply munch_weaken; [| exact MU2]. unfold sub_fp, WALL.
        cbn [outside]. intros a Ha. clear - Ha. lia. }
      pose proof (Frame.wmono_trans psegsUS m m1 m2 WM1 WM2) as WMW.
      destruct (K m2 (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x98))) t0' t1' t2' y11' a2' a3' a4' a5' a6' a7'
                  t3' t4' t5' t6' MUW WMW) as (KL & _ & _ & _).
      rewrite LEN' in KL. apply KL; [exact Hr | exact Hlt |].
      unfold linv. rewrite LEN'.
      split; [eapply GzqLeafPfU.sys_cells_munch; [exact SC1 | exact MU2 | exact WM2 |]; cbn [disjoint_from];
              clear - A_hs; unfold apartL in A_hs; lia |].
      split; [exact WF' |].
      split; [eapply rw_cells_transport; [exact EC1 | exact MU2 | exact WM2 |]; cbn [disjoint_from cells_size csize];
              clear - A_he; unfold apartL in A_he; lia |].
      split; [exact ER' |].
      split; [apply (stk_munch_cell m1 m2 lo spc hv _ ltac:(clear - G_p G_plo; lia) ltac:(clear - G_sp; lia) ST1 MU2 WM2 HH2) |].
      split; [exact MI2 |]. split; [exact HC2 |]. split; [exact HH2 |]. split; [lia |].
      split; [eapply rw_cells_transport; [exact P1 | exact MU2 | exact WM2 |]; cbn [disjoint_from cells_size csize];
              clear - A_hu LEN' Hlt H0h; unfold apartL in A_hu; lia |].
      split; [eapply rw_cells_transport; [rewrite LEN', JRE in S1; exact S1 | exact MU2 | exact WM2 |];
              cbn [disjoint_from cells_size csize]; clear - A_hu RRL Hlt H0h HL; unfold apartL in A_hu; lia |].
      exists j1. eapply rw_cells_transport; [exact FR1 | exact MU2 | exact WM2 |]. cbn [disjoint_from cells_size csize].
      clear - A_hr G_lo; unfold apartL in A_hr; lia.
    -  
      intros m2 Hr Hge MU2 WM2 MI2 HH2 HC2 y11'.
      specialize (RRL Hr).
      assert (LEN' : Z.of_nat (length (acc ++ bs)) = h + r) by (rewrite length_app, Nat2Z.inj_add, RRL; reflexivity).
      assert (MUW : munch WALL m m2).
      { eapply munch_trans; [exact MU1W |]. eapply munch_weaken; [| exact MU2]. unfold sub_fp, WALL.
        cbn [outside]. intros a Ha. clear - Ha. lia. }
      pose proof (Frame.wmono_trans psegsUS m m1 m2 WM1 WM2) as WMW.
      destruct (K m2 (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x98))) t0' t1' t2' y11' a2' a3' a4' a5' a6' a7'
                  t3' t4' t5' t6' MUW WMW) as (_ & KF & _ & _).
      apply KF; [exact Hr | exact Hge |].
      unfold linv. rewrite LEN'.
      split; [eapply GzqLeafPfU.sys_cells_munch; [exact SC1 | exact MU2 | exact WM2 |]; cbn [disjoint_from];
              clear - A_hs; unfold apartL in A_hs; lia |].
      split; [exact WF' |].
      split; [eapply rw_cells_transport; [exact EC1 | exact MU2 | exact WM2 |]; cbn [disjoint_from cells_size csize];
              clear - A_he; unfold apartL in A_he; lia |].
      split; [exact ER' |].
      split; [apply (stk_munch_cell m1 m2 lo spc hv _ ltac:(clear - G_p G_plo; lia) ltac:(clear - G_sp; lia) ST1 MU2 WM2 HH2) |].
      split; [exact MI2 |]. split; [exact HC2 |]. split; [exact HH2 |]. split; [clear - RR GET HL H0h; lia |].
      split; [eapply rw_cells_transport; [exact P1 | exact MU2 | exact WM2 |]; cbn [disjoint_from cells_size csize];
              clear - A_hu LEN' RR GET HL H0h; unfold apartL in A_hu; lia |].
      split; [eapply rw_cells_transport; [rewrite LEN', JRE in S1; exact S1 | exact MU2 | exact WM2 |];
              cbn [disjoint_from cells_size csize]; clear - A_hu RRL RR GET HL H0h; unfold apartL in A_hu;
              lia |].
      exists j1. eapply rw_cells_transport; [exact FR1 | exact MU2 | exact WM2 |]. cbn [disjoint_from cells_size csize].
      clear - A_hr G_lo; unfold apartL in A_hr; lia.
    -  
      intros m2 Hr MU2 WM2 MI2 HH2 HC2.
      assert (MUW : munch WALL m m2).
      { eapply munch_trans; [exact MU1W |]. eapply munch_weaken; [| exact MU2]. unfold sub_fp, WALL.
        cbn [outside]. intros a Ha. clear - Ha. lia. }
      pose proof (Frame.wmono_trans psegsUS m m1 m2 WM1 WM2) as WMW.
      destruct (K m2 (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x98))) t0' t1' t2' a1' a2' a3' a4' a5' a6' a7'
                  t3' t4' t5' t6' MUW WMW) as (_ & _ & KE & _).
      apply KE; [exact Hr |].
      unfold linv. fold h.
      split; [eapply GzqLeafPfU.sys_cells_munch; [exact SC1 | exact MU2 | exact WM2 |]; cbn [disjoint_from];
              clear - A_ps; unfold apartL in A_ps; lia |].
      split; [exact WF' |].
      split; [eapply rw_cells_transport; [exact EC1 | exact MU2 | exact WM2 |]; cbn [disjoint_from cells_size csize];
              clear - A_ep; unfold apartL in A_ep; lia |].
      split; [exact ER' |].
      split; [apply (Frame.stk_transport_disjoint psegsUS _ m1 m2 lo _ ST1 MU2 WM2); cbn [Frame.disjoint_from];
              clear - G_plo G_lo; lia |].
      split; [exact MI2 |]. split; [exact HC2 |]. split; [exact HH2 |]. split; [exact HL |].
      split; [eapply rw_cells_transport; [exact PF1 | exact MU2 | exact WM2 |]; cbn [disjoint_from cells_size csize];
              clear - A_up HL H0h; unfold apartL in A_up; unfold h in *; lia |].
      split; [eapply rw_cells_transport; [rewrite (SUFE (NIL ltac:(lia))) in SUF1; exact SUF1 | exact MU2 | exact WM2 |];
              cbn [disjoint_from cells_size csize]; clear - A_up HL H0h; unfold apartL in A_up; lia |].
      exists j1. eapply rw_cells_transport; [exact FR1 | exact MU2 | exact WM2 |]. cbn [disjoint_from cells_size csize].
      clear - G_plo G_lo; lia.
    -  
      intros Hr.
      destruct (K m1 (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x98))) t0' t1' t2' a1' a2' a3' a4' a5' a6' a7'
                  t3' t4' t5' t6' MU1W WM1) as (_ & _ & _ & KN).
      apply KN; [exact Hr |].
      unfold linv. fold h.
      split; [exact SC1 |]. split; [exact WF' |]. split; [exact EC1 |]. split; [exact ER' |].
      split; [exact ST1 |]. split; [exact MI1 |]. split; [exact HC1 |]. split; [exact HH1 |]. split; [exact HL |].
      split; [exact PF1 |]. split; [rewrite (SUFE (NIL ltac:(lia))) in SUF1; exact SUF1 |].
      exists j1. exact FR1.
  Qed.

   
  Lemma gz_load_loop_walk : forall (f : nat) (Q : machine_state -> Prop) (m : word -> option byte)
      (s : SysState.sysS) (e : Z) (acc : list Z) (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    linv g m s e acc -> (Z.to_nat (len - Z.of_nat (length acc)) < f)%nat ->
    (let '(r, acc', s', e') := GzLdModelU.load_pure f s e (gz_fd g) len acc in
     forall m' (ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       munch WALL m m' -> wmono psegsUS m m' ->
       (0 < r -> linv g m' s' e' acc' ->
          evt psegsUS Q (lstate (addr! (AddrUS.f_gz_load + 0x104)) ra' t0' t1' t2' (Z_to_bv 64 0) a1' a2' a3' a4' a5'
                           a6' a7' t3' t4' t5' t6' m'))
       /\ (r = 0 -> linvE (if gz_rd g then ef else 1) (gz_set_eof 1 g) m' s' e' acc' ->
          evt psegsUS Q (lstate (addr! (AddrUS.f_gz_load + 0x104)) ra' t0' t1' t2' (Z_to_bv 64 0) (Z_to_bv 64 1) a2'
                           a3' a4' a5' a6' a7' t3' t4' t5' t6' m'))
       /\ (r < 0 -> linv g m' s' e' acc' ->
          evt psegsUS Q (lstate (addr! (AddrUS.f_gz_load + 0xcc)) ra' t0' t1' t2' (Z_to_bv 64 r) (Z_to_bv 64 r) a2'
                           a3' a4' a5' a6' a7' t3' t4' t5' t6' m'))) ->
    evt psegsUS Q (lstate (addr! (AddrUS.f_gz_load + 0x64)) ra t0 t1 t2
                    (Z_to_bv 64 (bv_swrap 32 (Z.of_nat (length acc)))) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m).
  Proof.
    induction f as [|f IH]; intros Q m s e acc ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 INV HF K; [lia |].
    pose proof INV as INV0. destruct INV0 as (_ & WF & _ & ER & _ & _ & _ & _ & HL & _).
    pose proof (gz_load_turn Q m s e acc ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 INV) as T.
    cbn [GzLdModelU.load_pure] in K. cbv zeta in T, K.
    pose proof (GzReadFacts.sys_read_ret_len s e (gz_fd g)
                  (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false WF) as RRL.
    revert T K RRL.
    destruct (SysState.sys_read s e (gz_fd g) (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false)
      as [[[r e'] bs] s'] eqn:SR.
    intros T K RRL. cbv beta iota in RRL.
    apply T. intros m' ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU WM.
    split; [| split; [| split]].
    -  
      intros Hr Hlt INV'.
      replace (r <=? 0) with false in K by (symmetry; apply Z.leb_gt; exact Hr).
      replace (Z.of_nat (length acc) + r <? len) with true in K by (symmetry; apply Z.ltb_lt; exact Hlt).
      specialize (RRL Hr).
      revert K.
      destruct (GzLdModelU.load_pure f s' e' (gz_fd g) len (acc ++ bs)) as [[[r2 acc2] s2] e2] eqn:LP.
      intros K.
      eapply IH; [exact INV' | rewrite length_app, Nat2Z.inj_add, RRL; lia |].
      rewrite LP.
      intros m'' ra'' t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' MU'' WM''.
      apply (K m'' ra'' t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6''
               (munch_trans _ _ _ _ MU MU'') (Frame.wmono_trans psegsUS m m' m'' WM WM'')).
    -  
      intros Hr Hge INV'.
      replace (r <=? 0) with false in K by (symmetry; apply Z.leb_gt; exact Hr).
      replace (Z.of_nat (length acc) + r <? len) with false in K by (symmetry; apply Z.ltb_ge; exact Hge).
      apply (proj1 (K m' ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU WM) Hr INV').
    -  
      intros Hr INV'. subst r. cbn in K.
      apply (proj1 (proj2 (K m' ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU WM)) eq_refl INV').
    -  
      intros Hr INV'.
      replace (r <=? 0) with true in K by (symmetry; apply Z.leb_le; lia).
      apply (proj2 (proj2 (K m' ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU WM)) Hr INV').
  Qed.

  

  Definition WENTRY : list (Z * Z) := [(spc, spc + 64); (p + 76, p + 80); (EA, EA + 4); (hv, hv + 4)].
  Lemma gz_load_start : forall (Q : machine_state -> Prop) (m : word -> option byte) (x2e : word) (g_in : gzst)
      (x5 x6 x7 x14 x15 x16 x17 x28 x29 x30 x31 ev hw0 : word) (s : SysState.sysS),
    g = gz_set_again 0 g_in -> bv_unsigned x2e = spc + 64 -> x2 = Z_to_bv 64 (bv_unsigned x2e + -64) ->
    stk psegsUS m lo (bv_unsigned x2e) -> mem_inv psegsUS m -> p mod 8 = 0 ->
    rw_cells psegsUS m (p + 4) (GzLdXPreU.gz_cells_t g_in pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    0 < EA -> EA mod 4 = 0 -> rw_cells psegsUS m EA [C4 ev] ->
    hv mod 4 = 0 -> rw_cells psegsUS m hv [C4 hw0] ->
    TrampSysStmt.sys_cells psegsUS AddrUS.d_fabsent m s -> SysState.sys_wf s ->
    rw_cells psegsUS m b [CB (Z.to_nat len) junk0] ->
    (forall (m' : word -> option byte) (y5 y6 y7 y12 y13 y14 y15 y16 y17 : word),
       munch WENTRY m m' -> wmono psegsUS m m' -> linv g m' s 0 [] ->
       evt psegsUS Q (lstate (addr! (AddrUS.f_gz_load + 0x64)) (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x40))) y5 y6 y7
                        (Z_to_bv 64 (bv_swrap 32 (Z.of_nat (length (@nil Z))))) (Z_to_bv 64 b) y12 y13 y14 y15 y16
                        y17 x28 x29 x30 x31 m')) ->
    evt psegsUS Q (MS (mkR r1 x2e x3 x4 x5 x6 x7 r8 r9 (Z_to_bv 64 p) (Z_to_bv 64 b) x19 (Z_to_bv 64 hv) x14 x15 x16
                         x17 r18 r19 r20 r21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! AddrUS.f_gz_load)) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m x2e g_in x5 x6 x7 x14 x15 x16 x17 x28 x29 x30 x31 ev hw0 s EG E2 X2 ST MI P8 HC E0 E4 EC H4 HH
      SC WF BU K.
    eapply (GzLdXPreU.gz_load_entry Q m F fc r1 x2e x3 x4 x5 x6 x7 r8 r9 (Z_to_bv 64 b) x19 (Z_to_bv 64 hv)
              x14 x15 x16 x17 r18 r19 r20 r21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 p lo hv g_in
              pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 ev hw0 ST ltac:(lia) MI G_p P8 G_plo HC G_tp E0
              E4 EC ltac:(clear - A_ep; unfold apartL in A_ep; lia)
              ltac:(clear - A_er E2 G_lo; unfold apartL in A_er; lia)
              ltac:(rewrite unsigned_lit by lia; reflexivity) H4 HH
              ltac:(clear - A_hp; unfold apartL in A_hp; lia) ltac:(clear - A_hr E2 G_lo; unfold apartL in A_hr; lia)
              ltac:(clear - A_he; unfold apartL in A_he; lia)).
    intros m' y5 y6 y7 y12 y13 y14 y15 y16 y17 MU WM MI' ST' (j1 & FR) HC' EC' HH'.
    replace (bv_unsigned x2e + -64) with spc in ST', FR by lia.
    rewrite <- X2.
    rewrite <- EG in HC'.
    rewrite (unsigned_lit b) by lia.
    replace (bv_unsigned x2e - 64) with spc in MU by lia.
    assert (MUW : munch WENTRY m m').
    { eapply munch_weaken; [| exact MU]. unfold sub_fp, WENTRY. cbn [outside]. intros a Ha. clear - Ha E2. lia. }
    eapply K; [exact MUW | exact WM |].
    unfold linv. cbn [length skipn Nat2Z.inj Z.of_nat].
    split; [eapply GzqLeafPfU.sys_cells_munch; [exact SC | exact MU | exact WM |]; cbn [disjoint_from];
            clear - A_rs A_ps A_es A_hs G_lo E2; unfold apartL in A_rs, A_ps, A_es, A_hs; lia |].
    split; [exact WF |]. split; [exact EC' |]. split; [lia |].
    split; [exact ST' |]. split; [exact MI' |]. split; [exact HC' |].
    split; [change (bv_swrap 32 0) with 0; exact HH' |]. split; [lia |].
    assert (BU' : rw_cells psegsUS m' b [CB (Z.to_nat len) junk0]).
    { eapply rw_cells_transport; [exact BU | exact MU | exact WM |]. cbn [disjoint_from cells_size csize].
      clear - A_ur A_up A_ue A_hu G_lo G_len E2; unfold apartL in A_ur, A_up, A_ue, A_hu; lia. }
    split.
    - pose proof BU' as BU0.
      apply (rw_cells_rebytesL m' b _ [CB 0 []; CB (Z.to_nat len) junk0]) in BU0.
      + apply (rw_cells_split2L m' b [CB 0 []] [CB (Z.to_nat len) junk0]) in BU0. exact (proj1 BU0).
      + pose proof BU' as [[W _] _]. cbn [cells_wf cell_wf] in W |- *. destruct W as [W _].
        split; [reflexivity | split; [exact W | exact I]].
      + reflexivity.
    - split; [replace (b + 0) with b by lia; replace (len - 0) with len by lia; exact BU' |].
      exists j1. exact FR.
  Qed.

   
  Lemma linv_pstore : forall (gs gs' : gzst) (m m' : word -> option byte) (s : SysState.sysS) (e : Z) (acc : list Z)
      (o : Z), 4 <= o -> o + 4 <= 248 ->
    linv gs m s e acc -> munch [(p + o, p + o + 4)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
    rw_cells psegsUS m' (p + 4) (GzLdXPreU.gz_cells_t gs' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    linv gs' m' s e acc.
  Proof.
    intros gs gs' m m' s e acc o O0 O4 INV MU WM MI' HC'.
    destruct INV as (SC & WF & EC & ER & ST & MI & HC & HH & HL & PF & SF & (j1 & FR)).
    unfold linv.
    split; [eapply GzqLeafPfU.sys_cells_munch; [exact SC | exact MU | exact WM |]; cbn [disjoint_from];
            clear - A_ps O0 O4; unfold apartL in A_ps; lia |].
    split; [exact WF |].
    split; [eapply rw_cells_transport; [exact EC | exact MU | exact WM |]; cbn [disjoint_from cells_size csize];
            clear - A_ep O0 O4; unfold apartL in A_ep; lia |].
    split; [exact ER |].
    split; [apply (Frame.stk_transport_disjoint psegsUS _ m m' lo _ ST MU WM); cbn [Frame.disjoint_from];
            clear - G_plo G_lo O0 O4; lia |].
    split; [exact MI' |]. split; [exact HC' |].
    split; [eapply rw_cells_transport; [exact HH | exact MU | exact WM |]; cbn [disjoint_from cells_size csize];
            clear - A_hp O0 O4; unfold apartL in A_hp; lia |].
    split; [exact HL |].
    split; [eapply rw_cells_transport; [exact PF | exact MU | exact WM |]; cbn [disjoint_from cells_size csize];
            clear - A_up HL O0 O4; unfold apartL in A_up; lia |].
    split; [eapply rw_cells_transport; [exact SF | exact MU | exact WM |];
            cbn [disjoint_from cells_size csize]; clear - A_up HL O0 O4; unfold apartL in A_up; lia |].
    exists j1. eapply rw_cells_transport; [exact FR | exact MU | exact WM |]. cbn [disjoint_from cells_size csize].
    clear - G_plo G_lo O0 O4; lia.
  Qed.

  Hypothesis STR : StrErrorStmtSU.strerrorSU_stmt.

  

  Lemma gz_load_machine : forall (Q : machine_state -> Prop) (m : word -> option byte) (x2e : word) (g_in : gzst)
      (x5 x6 x7 x14 x15 x16 x17 x28 x29 x30 x31 ev hw0 L : word) (s : SysState.sysS),
    g = gz_set_again 0 g_in -> bv_unsigned x2e = spc + 64 -> x2 = Z_to_bv 64 (bv_unsigned x2e + -64) ->
    stk psegsUS m lo (bv_unsigned x2e) -> mem_inv psegsUS m -> p mod 8 = 0 ->
    rw_cells psegsUS m (p + 4) (GzLdXPreU.gz_cells_t g_in pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    0 < EA -> EA mod 4 = 0 -> rw_cells psegsUS m EA [C4 ev] ->
    hv mod 4 = 0 -> rw_cells psegsUS m hv [C4 hw0] ->
    TrampSysStmt.sys_cells psegsUS AddrUS.d_fabsent m s -> SysState.sys_wf s ->
    rw_cells psegsUS m b [CB (Z.to_nat len) junk0] ->
     
    (forall m', munch (WENTRY ++ WALL) m m' -> wmono psegsUS m m' ->
       ro_cells psegsUS m' (bv_unsigned x4 - 48) [C8 L] /\ exists c, ro_cells psegsUS m' (bv_unsigned L + 40) [C8 c]) ->
    let '(r, bytes, s', e') := GzLdModelU.load_pure (S (Z.to_nat len)) s 0 (gz_fd g) len [] in
    (forall m' (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       (0 <= r \/ (e' = 11 /\ bytes <> [])) ->
       munch (WENTRY ++ WALL) m m' -> wmono psegsUS m m' ->
       linvE (if r =? 0 then (if gz_rd g then ef else 1) else ef)
         (if r <? 0 then gz_set_again 1 g else if r =? 0 then gz_set_eof 1 g else g) m' s' e' bytes ->
       Q (MS (mkR r1 (Z_to_bv 64 (spc + 64)) x3 x4 t0 t1 t2 r8 r9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 r18 r19 r20 r21
                  x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
             F (ret_pc r1) fc None m' (seg_rom psegsUS))) ->
    (forall m' (t0 t1 t2 a2v a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       r < 0 -> ~ (e' = 11 /\ bytes <> []) ->
       munch (WENTRY ++ WALL) m m' -> wmono psegsUS m m' ->
       linv (if e' =? 11 then gz_set_again 1 g else g) m' s' e' bytes ->
       AddrUS.d_errmsgstr <= bv_unsigned a2v ->
       bv_unsigned a2v + Z.of_nat (length (StrError.strerror_m e')) + 1 <= AddrUS.d_errmsgstr + AddrUS.dz_errmsgstr ->
       bytes_at psegsUS m' (bv_unsigned a2v) (map (Z_to_bv 8) (StrError.strerror_m e' ++ [0])) ->
       evt psegsUS Q (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x100))) x2 x3 x4 t0 t1 t2 (Z_to_bv 64 p)
                            (Z_to_bv 64 hv) (Z_to_bv 64 p) (Z_to_bv 64 (-1)) a2v a3 a4 a5 a6 a7 (Z_to_bv 64 EA) x19
                            (Z_to_bv 64 b) (Z_to_bv 64 (Z.b2z (0 <? b))) x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                       F (Z_to_bv 64 (addr! AddrUS.f_gz_error)) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR r1 x2e x3 x4 x5 x6 x7 r8 r9 (Z_to_bv 64 p) (Z_to_bv 64 b) x19 (Z_to_bv 64 hv) x14 x15 x16
                         x17 r18 r19 r20 r21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! AddrUS.f_gz_load)) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m x2e g_in x5 x6 x7 x14 x15 x16 x17 x28 x29 x30 x31 ev hw0 L s EG E2 X2 ST MI P8 HC E0 E4 EC H4 HH
      SC WF BU KEEPL.
    destruct (GzLdModelU.load_pure (S (Z.to_nat len)) s 0 (gz_fd g) len []) as [[[r bytes] s'] e'] eqn:LP.
    intros KOK KERR.
    eapply gz_load_start; [exact EG | exact E2 | exact X2 | exact ST | exact MI | exact P8 | exact HC | exact E0 |
                           exact E4 | exact EC | exact H4 | exact HH | exact SC | exact WF | exact BU |].
    intros m1 y5 y6 y7 y12 y13 y14 y15 y16 y17 MU1 WM1 INV1.
    eapply (gz_load_loop_walk (S (Z.to_nat len)) Q m1 s 0 [] _ y5 y6 y7 _ y12 y13 y14 y15 y16 y17 x28 x29 x30 x31 INV1
              ltac:(cbn [length Z.of_nat]; lia)).
    rewrite LP.
    intros m2 ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU2 WM2.
    assert (MU12 : munch (WENTRY ++ WALL) m m2).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU1] | eapply munch_weaken; [| exact MU2]];
        unfold sub_fp, WENTRY, WALL; cbn [app outside]; intros a Ha; clear - Ha; lia. }
    pose proof (Frame.wmono_trans psegsUS m m1 m2 WM1 WM2) as WM12.
    split; [| split].
    -  
      intros Hr INV2. pose proof INV2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (j1 & FR2)).
      unfold lstate. eapply GzLdXPreU.gz_load_epi; [exact FR2 |].
      apply (KOK m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' ltac:(lia) MU12 WM12).
      replace (r <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; lia). exact INV2.
    -  
      intros Hr INV2. subst r. pose proof INV2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (j1 & FR2)).
      unfold lstate. eapply GzLdXPreU.gz_load_epi; [exact FR2 |].
      exact (KOK m2 t0' t1' t2' (Z_to_bv 64 1) a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' ltac:(lia) MU12 WM12 INV2).
    -  
      intros Hr INV2. pose proof INV2 as (SC2 & WF2 & EC2 & ER2 & ST2 & MI2 & HC2 & HH2 & HL2 & _).
      unfold lstate.
      eapply (GzLdXPreU.gz_load_errno Q m2 F fc ra' x2 x3 x4 t0' t1' t2' (Z_to_bv 64 r) (Z_to_bv 64 r) a2' a3' a4' a5'
                a6' a7' x19 (Z_to_bv 64 b) (Z_to_bv 64 (Z.b2z (0 <? b))) x22 x23 x24 x25 x26 x27 t3' t4' t5' t6' p hv
                (Z.of_nat (length bytes)) e' g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HC2 G_p HH2
                ltac:(lia) ltac:(clear - A_hp; unfold apartL in A_hp; lia) G_tp EC2 ltac:(lia)
                ltac:(clear - A_ep; unfold apartL in A_ep; lia) MI2).
      +  
        intros N11. destruct (KEEPL m2 MU12 WM12) as [LL (c & LC)].
        eapply (GzLdTailU.gz_load_strerr STR Q m2 F fc ra' x2 x3 x4 t0' t1' t2' (Z_to_bv 64 hv) (Z_to_bv 64 11) a2' a3'
                  a4' a5' a6' a7' (Z_to_bv 64 EA) x19 (Z_to_bv 64 b) (Z_to_bv 64 (Z.b2z (0 <? b))) x22 x23 x24 x25
                  x26 x27 t3' t4' t5' t6' L c p e' ltac:(lia) ltac:(lia) LL LC MI2).
        intros a2v y11 B0 B1 BY.
        apply (KERR m2 t0' t1' t2' a2v a3' a4' a5' a6' a7' t3' t4' t5' t6' Hr ltac:(intros [E _]; exact (N11 E))
                 MU12 WM12); [| exact B0 | exact B1 | exact BY].
        replace (e' =? 11) with false by (symmetry; apply Z.eqb_neq; exact N11). exact INV2.
      +  
        intros m3 E11 H0 MU3 WM3 MI3 HC3.
        assert (MU3' : munch [(p + 76, p + 76 + 4)] m2 m3) by (replace (p + 76 + 4) with (p + 80) by lia; exact MU3).
        assert (INV3 : linv (gz_set_again 1 g) m3 s' e' bytes)
          by (eapply (linv_pstore g _ m2 m3 s' e' bytes 76); [lia | lia | exact INV2 | exact MU3' | exact WM3 | exact MI3 |
                                                               exact HC3]).
        pose proof INV3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (j1 & FR3)).
        eapply GzLdXPreU.gz_load_epi; [exact FR3 |].
        assert (MU13 : munch (WENTRY ++ WALL) m m3).
        { eapply munch_trans; [exact MU12 | eapply munch_weaken; [| exact MU3]].
          unfold sub_fp, WENTRY, WALL; cbn [app outside]; intros a Ha; clear - Ha; lia. }
        apply (KOK m3 t0' t1' t2' (Z_to_bv 64 11) a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                 ltac:(right; split; [exact E11 | intros E; subst bytes; cbn in H0; lia]) MU13
                 (Frame.wmono_trans psegsUS m m2 m3 WM12 WM3)).
        replace (r <? 0) with true by (symmetry; apply Z.ltb_lt; exact Hr).
        replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; lia). exact INV3.
      +  
        intros m3 E11 H0 MU3 WM3 MI3 HC3.
        assert (MU3' : munch [(p + 76, p + 76 + 4)] m2 m3) by (replace (p + 76 + 4) with (p + 80) by lia; exact MU3).
        assert (INV3 : linv (gz_set_again 1 g) m3 s' e' bytes)
          by (eapply (linv_pstore g _ m2 m3 s' e' bytes 76); [lia | lia | exact INV2 | exact MU3' | exact WM3 | exact MI3 |
                                                               exact HC3]).
        assert (MU13 : munch (WENTRY ++ WALL) m m3).
        { eapply munch_trans; [exact MU12 | eapply munch_weaken; [| exact MU3]].
          unfold sub_fp, WENTRY, WALL; cbn [app outside]; intros a Ha; clear - Ha; lia. }
        pose proof (Frame.wmono_trans psegsUS m m2 m3 WM12 WM3) as WM13.
        destruct (KEEPL m3 MU13 WM13) as [LL (c & LC)].
        subst e'.
        eapply (GzLdTailU.gz_load_strerr STR Q m3 F fc ra' x2 x3 x4 t0' t1' t2' (Z_to_bv 64 hv) (Z_to_bv 64 11) a2' a3'
                  a4' a5' a6' a7' (Z_to_bv 64 EA) x19 (Z_to_bv 64 b) (Z_to_bv 64 (Z.b2z (0 <? b))) x22 x23 x24 x25
                  x26 x27 t3' t4' t5' t6' L c p 11 ltac:(lia) ltac:(lia) LL LC MI3).
        intros a2v y11 B0 B1 BY.
        apply (KERR m3 t0' t1' t2' a2v a3' a4' a5' a6' a7' t3' t4' t5' t6' Hr
                 ltac:(intros [_ NE]; apply NE; destruct bytes; [reflexivity | cbn in H0; lia]) MU13 WM13);
          [| exact B0 | exact B1 | exact BY].
        exact INV3.
  Qed.
End Loop.
