(*                           (                    ,             's hand-over       ;                  ):      SPEED FIX of
               's port 76c2f622 (rtf20: 67.2 s u, 6 sentences over 2.0 s u). PROOFS ONLY: the 44 declarations' statements are
   unchanged (                  vs 76c2f622: 44 / 44). Changes:
   - the two `destruct ..; ( block )` sentences: snw2A's TAIL as one `all:` sentence per step (store_done per goal), and
     sn_write_specA's MID0 k1 > 0 case as two bullets, one sentence per step;
   - whole-context lias as `clear - <facts>; lia`: the munch window inclusion (23.6 s), the destination transport (7.1 s),
     the cursor arithmetic and the buffer transport in MID;
   - ashsafe_snwW_sub by 14 explicit terms (the eassumption search was 2.4 s);
   - snw1bA's application split into one `all:` sentence per tactic;
   - before each memcpy transport_after_call: dead non-arithmetic facts cleared, the separation facts it does not need
     hidden (hideA) and restored after; in the k1 > 0 case with a chunk, the chunk's bytes carried across memcpy's window by
     bytes_at_transport first;
   - `do 8 zs` as two `do 4 zs`.
   Result (cold, load 108): file 25.4 s u, slowest sentence 1.67 s u, Qed 1.0 s u. *)
(*                         (claim              , phase 3 VSN; RULING     names kept): r2 port of the 11-15        
   D17b/AsanW/F_sn_writeA.v (replay-free) to D17b/DUA/Tr2/AsanW/F_sn_writeA.v = relabel_a1 + repath_a1 (5 symbol +
   offset relabels); declines_a1 finds no decimal image literal left. *)
(* reloc14 2d1d856c8387b6bf9e5d38201381556a *)
(* mmap-port ((d), printf on ASan): DU/Pf/F_sn_write on the s16 ASan image in the footprint form: musl's
   sn_write(f, s, l) ([a1115]) on vsnprintf's FILE: copy MIN(c->n, wpos - wbase) buffered bytes and then MIN(c->n, l)
   bytes of the chunk to c->s, advance the cookie, NUL-terminate, reset wpos / wbase, return l. Both copies go through
   ASan's memcpy interceptor (u2's AsanW/Stdio_kitI.memcpy_callw: each range's shadow clean, the runtime cells, 2240
   bytes of stack below sn_write's frame). DU's proof, with the interceptor's premises carried from the entry memory
   across sn_write's own stores (ashenv_transport / shclean_transport_app over its munch window). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_syscalls StdioFiles Stdio_kit Stdio_kit2 Stdio_kitI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg F_snfileA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Notation mem := (word -> option byte).
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac fixK K := try (rewrite ?swrap32_small in K by lia); try (rewrite ?signed_of_Z in K by lia); try (rewrite ?Z.add_0_r in K).
Ltac brf K := if_cases K; zify_cond K; fixK K.
Ltac fix_ret := lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.

Section CANSEC1. Context {rc : runConstT}.

Lemma rw_CB_lengthA : forall m A n (bs : list byte), rw_cells asegs m A [CB n bs] -> length bs = n.
Proof. intros m A n bs [[[H _] _] _]. exact H. Qed.

Lemma firstn_app_minA : forall (p l K : nat) (pend bs : list byte),
  length pend = p -> length bs = l -> (K <= p + l)%nat ->
  firstn K (pend ++ bs) = firstn (Nat.min K p) pend ++ firstn (K - p) bs.
Proof.
  intros p l K pend bs Lp Lb HK. rewrite firstn_app, Lp.
  destruct (Nat.le_gt_cases K p) as [Hle|Hgt].
  - rewrite Nat.min_l by lia. replace (K - p)%nat with 0%nat by lia. reflexivity.
  - rewrite Nat.min_r by lia. rewrite firstn_all2 by lia. rewrite (firstn_all2 pend) by lia. reflexivity.
Qed.

Definition hideA (P : Prop) := P.

(** sn_write's frame: [CB 8 junk; s5 s4 s3 s2 s1 s0 ra] at sp-64 *)
Definition snw_frame (j8 : list byte) (s5v s4v s3v s2v s1v s0v rav : word) : list cell :=
  [CB 8 j8; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav].

(** what sn_write may change: its stack, the cookie, the destination window, wpos and wbase *)
Definition snwW (spv Fp Dlo Dhi lo : Z) : list (Z * Z) :=
  [(lo, spv); (Fp + 232, Fp + 248); (Dlo, Dhi); (Fp + 40, Fp + 48); (Fp + 56, Fp + 64)].

(** a copy's                (l = 0) or clean *)
Definition snw_src (m : mem) (Sa l SLO SHI RLO RHI : Z) : Prop :=
  l = 0 \/ (shclean m SLO SHI RLO RHI /\ SLO <= Sa /\ Sa + l <= SHI /\ SLO < SHI).

(* ================================================================= *)
(** ** part 2, from +0x7c: k2 = min(c->n, l) is in s3; the second copy, the NUL, the FILE reset, the epilogue *)
(* ================================================================= *)
Definition snw2_post (rav spv gp tp s0v s1v s2v s3v s4v s5v s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp cs cn Dlo Dhi bufp Sa l k2 : Z) (flags mode : word) (wend wpos wbase bsz : Z) (bs : list byte) (dn : nat) (junk : list byte) (lo : Z) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR rav spv gp tp t0 t1 t2 s0v s1v (Z_to_bv 64 l) a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc rav) fc None m' (seg_rom asegs)
    /\ munch (snwW (bv_unsigned spv) Fp Dlo Dhi lo) m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned spv)
    /\ rw_cells asegs m' Fp (snfile_cells flags wend bufp bufp bufp bsz mode (Fp + 232))
    /\ rw_cells asegs m' (Fp + 232) [C8 (Z_to_bv 64 (cs + k2)); C8 (Z_to_bv 64 (cn - k2))]
    /\ rw_cells asegs m' cs [CB (Z.to_nat k2) (firstn (Z.to_nat k2) bs); CB 1 [Z_to_bv 8 0]; CB (dn - S (Z.to_nat k2)) (skipn (S (Z.to_nat k2)) junk)]
    /\ (l = 0 \/ bytes_at asegs m' Sa bs).

Lemma snw2A : forall RNG (x1 gp tp t0 t1 t2 x11 x12 a3 a4 a5 a6 a7 x20 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (rav spv s0v s1v s2v s3v s4v s5v : word) (j8 : list byte)
    (F : bvmap 5 word) (fc : bv 32) (m0 m : mem)
    (Fp cs cn Dlo Dhi bufp Sa l k2 : Z) (flags mode : word) (wend wpos wbase bsz : Z) (bs junk : list byte) (dn : nat) (lo : Z)
    (SLOs SHIs RLOs RHIs SLOd SHId RLOd RHId : Z),
  let sp := (bv_unsigned spv - 64)%Z in
  k2 = Z.min cn l ->
  rw_cells asegs m sp (snw_frame j8 s5v s4v s3v s2v s1v s0v rav) ->
  rw_cells asegs m Fp (snfile_cells flags wend wpos wbase bufp bsz mode (Fp + 232)) ->
  rw_cells asegs m (Fp + 232) [C8 (Z_to_bv 64 cs); C8 (Z_to_bv 64 cn)] ->
  rw_cells asegs m cs [CB dn junk] -> Z.of_nat dn = cn + 1 ->
  (l = 0 \/ bytes_at asegs m Sa bs) -> zlength bs = l ->
  (0 <= cn) -> (cs + cn + 1 <= 2^47) -> (0 <= bufp < 2^64) -> (0 <= Sa) -> (Sa + l < 2^63) -> (0 <= l) ->
  (Fp + 248 <= 2^47) ->
  stk asegs m lo sp -> (lo + 64 <= bv_unsigned spv) -> (0 <= lo) -> (bv_unsigned spv + SNB_OFF <= Fp) -> mem_inv asegs m ->
  munch (snwW (bv_unsigned spv) Fp Dlo Dhi lo) m0 m -> wmono asegs m0 m ->
  (Fp + 248 <= cs \/ cs + cn + 1 <= Fp - SNB_OFF) -> (bv_unsigned spv <= cs \/ cs + cn + 1 <= lo) -> (Dlo <= cs) -> (cs + cn + 1 <= Dhi) ->
  (l = 0 \/ ((Sa + l <= lo \/ bv_unsigned spv <= Sa) /\ (Sa + l <= Fp - SNB_OFF \/ Fp + 248 <= Sa) /\ (Sa + l <= cs \/ cs + cn + 1 <= Sa))) ->
  (KHIGH <= lo) -> (lo <= sp - 2240) -> (l <= 2^40) -> ashenv m0 -> ashsafe (snwW (bv_unsigned spv) Fp Dlo Dhi lo) ->
  appW (snwW (bv_unsigned spv) Fp Dlo Dhi lo) ->
  snw_src m0 Sa l SLOs SHIs RLOs RHIs ->
  shclean m0 SLOd SHId RLOd RHId -> (SLOd <= cs) -> (cs + cn + 1 <= SHId) -> (SLOd < SHId) ->
  rng RNG lo (bv_unsigned spv - lo) -> rng_aimg RNG -> rng RNG Fp 248 -> rng RNG cs (cn + 1) -> (l = 0 \/ rng RNG Sa l) ->
  rng RNG (shad RLOs) (shad RHIs - shad RLOs) -> rng RNG (shad RLOd) (shad RHId - shad RLOd) ->
  evtF asegs RNG (snw2_post rav spv gp tp s0v s1v s2v s3v s4v s5v s6 s7 s8 s9 s10 s11 F fc Fp cs cn Dlo Dhi bufp Sa l k2 flags mode wend wpos wbase bsz bs dn junk lo m0)
    (MS (mkR x1 (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 l) (Z_to_bv 64 Fp) (Z_to_bv 64 cs) x11 x12 a3 a4 a5 a6 a7
             (Z_to_bv 64 Sa) (Z_to_bv 64 k2) x20 (Z_to_bv 64 (Fp + 232)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrAU.f_sn_write + 0x7c)) fc None m (seg_rom asegs)).
Proof.
  intros until RHId. cbv zeta. intros Ek2 FR FC CKC DST Hdn CH LB Hcn Hhi Hbufp HS HSl Hl HFhi ST LO LO0 SPF MI MU WM DSEP DSEP2 DLO DHI CHSEP
    KH LOD L40 ENV SAFE APW SRCC SHD SD1 SD2 SD3 RSTK RIMG RFC RD RS RSHs RSHd.
  unfold SNB_OFF in *.
  pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
  pose proof (rw_CB_lengthA _ _ _ _ DST) as LJ.
  unfold zlength in *.
  pose_word_ranges.
  assert (Hk2 : 0 <= k2 <= cn /\ k2 <= l) by (destruct (Z.min_spec cn l) as [[? E]|[? E]]; rewrite E in Ek2; lia).
  match type of CHSEP with ?T => change T with (hideA T) in CHSEP end.
  assert (CHb : hideA (l = 0 \/ bytes_at asegs m Sa bs)) by exact CH. clear CH.
  match type of SRCC with ?T => change T with (hideA T) in SRCC end.
  match type of ENV with ?T => change T with (hideA T) in ENV end.
  match type of SHD with ?T => change T with (hideA T) in SHD end.
  match type of RS with ?T => change T with (hideA T) in RS end.
  unfold snfile_cells in FC. unfold snw_frame in FR.
  (* the common end from +0xa4: *c->s = 0; wpos = wbase = buf; return l *)
  assert (TAIL : forall (m1 : mem) (y1 y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 y28 y29 y30 y31 : word) (restj : list byte),
    rw_cells asegs m1 (bv_unsigned spv - 64) [CB 8 j8; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
    rw_cells asegs m1 Fp (snfile_cells flags wend wpos wbase bufp bsz mode (Fp + 232)) ->
    rw_cells asegs m1 (Fp + 232) [C8 (Z_to_bv 64 (cs + k2)); C8 (Z_to_bv 64 (cn - k2))] ->
    rw_cells asegs m1 cs [CB (Z.to_nat k2) (firstn (Z.to_nat k2) bs)] ->
    rw_cells asegs m1 (cs + k2) [CB (dn - Z.to_nat k2) restj] -> restj = skipn (Z.to_nat k2) junk ->
    (l = 0 \/ (bytes_at asegs m1 Sa bs /\ (Sa + l <= cs \/ cs + cn + 1 <= Sa) /\ (Sa + l <= Fp - 400 \/ Fp + 248 <= Sa))) ->
    stk asegs m1 lo (bv_unsigned spv - 64) -> mem_inv asegs m1 ->
    munch (snwW (bv_unsigned spv) Fp Dlo Dhi lo) m0 m1 -> wmono asegs m0 m1 ->
    evtF asegs RNG (snw2_post rav spv gp tp s0v s1v s2v s3v s4v s5v s6 s7 s8 s9 s10 s11 F fc Fp cs cn Dlo Dhi bufp Sa l k2 flags mode wend wpos wbase bsz bs dn junk lo m0)
      (MS (mkR y1 (Z_to_bv 64 (bv_unsigned spv - 64)) gp tp y5 y6 y7 (Z_to_bv 64 l) (Z_to_bv 64 Fp) (Z_to_bv 64 (cs + k2)) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 Sa) (Z_to_bv 64 k2) x20 (Z_to_bv 64 (Fp + 232)) s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
          F (Z_to_bv 64 (AddrAU.f_sn_write + 0xa4)) fc None m1 (seg_rom asegs))).
  { intros m1 y1 y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 y28 y29 y30 y31 restj FR1 FC1 CK1 DC1 DR1 Erest CH1 ST1 MI1 MU1 WM1.
    clear FR FC CKC DST CHb CHSEP ST MI MU WM.
    unfold snfile_cells in FC1. unfold snwW in MU1.
    pose proof (rw_CB_lengthA _ _ _ _ DR1) as LR.
    pose proof (rw_cells_bound _ _ _ _ DR1) as RB. cbn [cells_size csize Nat.add] in RB.
    pose proof (u8arr_of_rw_cells _ _ _ _ _ DR1) as DA.
    pose proof (u8arr_store_ok asegs _ _ _ 0%Z (Z_to_bv 64 (cs + k2)) DA ltac:(rewrite LR; lia) ltac:(unfold wa; f_equal; lia)) as SOK.
    (*                     speed fix: the two cases' block as one `all:` sentence per step (was one 6.2 s sentence) *)
    destruct CH1 as [L0 | (BY & CSa & CSb)].
    all: zs.
    all: replace (Z_to_bv 64 (cs + k2)) with (wa (cs + k2 + 0)) by (unfold wa; f_equal; lia).
    all: pose proof (u8arr_write asegs _ _ _ 0%Z (Z_to_bv 8 0) DA ltac:(rewrite LR; lia)) as DA2.
    all: clear DA DR1.
    1: store_done.
    2: match type of CSb with ?T => change T with (hideA T) in CSb end.
    2: store_done.
    2: unfold hideA in CSb.
    all: pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as DR.
    all: rewrite upd_length, LR in DR.
    all: clear DA2.
    all: rewrite upd_firstn_skipn in DR by (rewrite LR; lia).
    all: change (firstn 0 restj) with (@nil byte) in DR.
    all: rewrite app_nil_l in DR.
    all: zs.
    all: zs.
    all: zs.
    all: zs.
    all: zs.
    all: zs.
    all: zs.
    all: zs.
    all: zs.
    all: zs.
    all: zs.
    all: zs.
    all: zs.
    all: release_frame FR1 ST1 (bv_unsigned spv).
    all: try replace (bv_unsigned spv - 64 + 64)%Z with (bv_unsigned spv) by lia.
    all: rewrite ?(Z_to_bv_bv_unsigned spv).
    all: apply evtF_done; unfold snw2_post, snwW; repeat (lazymatch goal with |- ex _ => eexists end);
      split; [cbv delta [mkR]; reflexivity|];
      split; [exact MU1|]; split; [exact WM1|]; split; [assumption|]; split; [exact ST1|];
      split; [unfold snfile_cells; match goal with H : rw_cells _ _ ?a _ |- rw_cells _ _ ?a _ => exact H end|];
      split; [exact CK1|];
      split;
      [ apply (proj2 (rw_cells_app asegs _ _ [_] _)); split; [exact DC1|];
        cbn [cells_size csize Nat.add]; rewrite Nat.add_0_r, Z2Nat.id by lia;
        apply (rw_cells_split_CB asegs _ _ [] (dn - Z.to_nat k2) _ [] [1; dn - Z.to_nat k2 - 1]%nat) in DR; [ | cbn; lia ];
        cbn [mk_CB_cells app firstn skipn] in DR; rewrite Erest, ?skipn_skipn in DR;
        replace (S (Z.to_nat 0 + Z.to_nat k2))%nat with (S (Z.to_nat k2)) in DR by lia; rewrite firstn_O in DR;
        replace (dn - S (Z.to_nat k2))%nat with (dn - Z.to_nat k2 - 1)%nat by lia;
        rewrite firstn_all2 in DR by (rewrite length_skipn, LJ; lia);
        first [exact DR | let t := type of DR in idtac "DR:" t; match goal with |- ?g => idtac "GOAL:" g end; fail]
      | first [left; exact L0 | right; assumption] ]. }
  zs. brf K.
  - (* k2 = 0: nothing to copy *)
    replace (Z_to_bv 64 cs : word) with (Z_to_bv 64 (cs + k2) : word) by (rewrite K, Z.add_0_r; reflexivity).
    eapply (TAIL m x1 x11 x12 a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 junk); try eassumption.
    + replace (cs + k2)%Z with cs by lia. replace (cn - k2)%Z with cn by lia. exact CKC.
    + rewrite K. cbn [Z.to_nat firstn]. apply (rw_cells_split_CB asegs _ _ [] dn junk [] [0; dn]%nat) in DST; [|cbn; lia].
      cbn [mk_CB_cells app firstn skipn] in DST. apply (proj1 (rw_cells_app asegs _ _ [_] _)) in DST. exact (proj1 DST).
    + rewrite K, Z.add_0_r. replace (dn - Z.to_nat 0)%nat with dn by lia. exact DST.
    + rewrite K. reflexivity.
    + unfold hideA in CHb, CHSEP. destruct CHb as [L0 | CH]; [left; exact L0|]. destruct CHSEP as [L0 | (CS1 & CS2 & CS3)]; [left; exact L0|].
      right. split; [exact CH|]. split; [exact CS3 | exact CS2].
  - (* k2 <> 0: memcpy(c->s, s, k2) *)
    unfold hideA in CHb, CHSEP, SRCC, ENV, SHD, RS. destruct CHb as [L0 | CH]; [exfalso; lia|].
    destruct RS as [L0 | RS]; [exfalso; lia|]. destruct CHSEP as [L0 | (CS1 & CS2 & CS3)]; [exfalso; lia|].
    destruct SRCC as [L0 | (SHS & SS1 & SS2 & SS3)]; [exfalso; lia|].
    pose proof (bytes_at_bound _ _ _ _ CH) as BSB.
    apply (rw_cells_split_CB asegs _ _ [] dn junk [] [Z.to_nat k2; dn - Z.to_nat k2]%nat) in DST; [ | cbn; lia ].
    cbn [mk_CB_cells app] in DST.
    apply (proj1 (rw_cells_app asegs _ _ [_] _)) in DST. destruct DST as [DSTa DSTb]. cbn [cells_size csize Nat.add] in DSTb.
    pose proof (bytes_at_app asegs m Sa (firstn (Z.to_nat k2) bs) (skipn (Z.to_nat k2) bs)) as BAPP. rewrite firstn_skipn in BAPP.
    destruct (proj1 BAPP CH) as [SRCa SRCb]. clear BAPP.
    zs. zs. zs.
    unfold snwW in MU, SAFE, APW.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (ashenv_transport _ _ _ ENV MU WM SAFE) as ENVc;
      pose proof (shclean_transport_app _ _ _ _ _ _ _ SHS MU WM APW ltac:(lia)) as SHSc;
      pose proof (shclean_transport_app _ _ _ _ _ _ _ SHD MU WM APW ltac:(lia)) as SHDc
    end.
    eapply evtF_cut.
    { eapply (memcpy_callw RNG SLOs SHIs RLOs RHIs SLOd SHId RLOd RHId) with (src := firstn (Z.to_nat k2) bs) (junk := firstn (Z.to_nat k2) junk) (lo := lo);
        [ exact SRCa | rewrite length_firstn; lia | exact DSTa | lia | lia | lia | lia | assumption | lia
        | match goal with H : stk _ _ lo _ |- _ => exact H end | lia | exact KH | exact ENVc
        | exact SHSc | lia | lia | exact SHDc | lia | lia | lia | lia | lia | exact RIMG
        | eapply rng_sub'; [exact RSTK| lia] | eapply rng_sub'; [exact RS| lia] | eapply rng_sub'; [exact RD| lia]
        | exact RSHs | exact RSHd ]. }
    cbv beta. intros ms' P. unfold memcpy_postv in P.
    destruct P as (x5' & x6' & x7' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28' & x29' & x30' & x31' & m' & -> & MUc & WMc & MIc & STc & DSTa' & SRCa').
    clear SRCa ENVc SHSc SHDc.
    (*                      the memcpy-only facts that are neither arithmetic nor footprint are dead here; fewer facts for
       transport_after_call to carry (the bounds and the footprint facts stay: it needs them) *)
    clear ENV SAFE APW SHS SHD.
    (* the source-vs-buffer separation CS2 is not needed across the call: hidden from its lias, back after it *)
    match type of CS2 with ?T => change T with (hideA T) in CS2 end.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m' MUc WMc; clear MUc WMc end.
    unfold hideA in CS2.
    fix_ret.
    (* c->s += k2; c->n -= k2 *)
    zs. zs. zs. zs. zs. zs.
    eapply TAIL; try eassumption.
    + rewrite Nat.add_0_r in DSTb. rewrite firstn_all2 in DSTb by (rewrite length_skipn, LJ; lia).
      eapply (fun HH => HH). replace (cs + k2)%Z with (cs + Z.of_nat (Z.to_nat k2))%Z by lia. exact DSTb.
    + reflexivity.
    + right. split; [|split; [exact CS3 | exact CS2]].
      match goal with H : bytes_at _ ?mm Sa bs |- bytes_at _ ?mm Sa bs => exact H end.
Qed.

(** the munch window shrinks with the destination window *)
Lemma disjoint_from_snwW_sub : forall spv Fp Dlo Dhi Dlo' Dhi' lo a n,
  disjoint_from (snwW spv Fp Dlo Dhi lo) a n -> Dlo <= Dlo' -> Dhi' <= Dhi -> disjoint_from (snwW spv Fp Dlo' Dhi' lo) a n.
Proof.
  intros spv Fp Dlo Dhi Dlo' Dhi' lo a n H H1 H2. unfold snwW in *. cbn [disjoint_from] in *.
  destruct H as (E1 & E2 & E3 & E4 & E5 & E6).
  split; [exact E1|]. split; [exact E2|]. split; [clear - E3 H1 H2; lia|]. split; [exact E4|]. split; [exact E5| exact E6].
Qed.
Lemma ashsafe_snwW_sub : forall spv Fp Dlo Dhi Dlo' Dhi' lo,
  ashsafe (snwW spv Fp Dlo Dhi lo) -> Dlo <= Dlo' -> Dhi' <= Dhi -> ashsafe (snwW spv Fp Dlo' Dhi' lo).
Proof.
  intros spv Fp Dlo Dhi Dlo' Dhi' lo H H1 H2. unfold ashsafe in *.
  destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
  (*                      explicit terms for the 14 conjuncts (the eassumption search was 2.4 s) *)
  exact (conj (disjoint_from_snwW_sub _ _ _ _ _ _ _ _ _ A1 H1 H2) (conj (disjoint_from_snwW_sub _ _ _ _ _ _ _ _ _ A2 H1 H2)
        (conj (disjoint_from_snwW_sub _ _ _ _ _ _ _ _ _ A3 H1 H2) (conj (disjoint_from_snwW_sub _ _ _ _ _ _ _ _ _ A4 H1 H2)
        (conj (disjoint_from_snwW_sub _ _ _ _ _ _ _ _ _ A5 H1 H2) (conj (disjoint_from_snwW_sub _ _ _ _ _ _ _ _ _ A6 H1 H2)
        (conj (disjoint_from_snwW_sub _ _ _ _ _ _ _ _ _ A7 H1 H2) (conj (disjoint_from_snwW_sub _ _ _ _ _ _ _ _ _ A8 H1 H2)
        (conj (disjoint_from_snwW_sub _ _ _ _ _ _ _ _ _ A9 H1 H2) (conj (disjoint_from_snwW_sub _ _ _ _ _ _ _ _ _ A10 H1 H2)
        (conj (disjoint_from_snwW_sub _ _ _ _ _ _ _ _ _ A11 H1 H2) (conj (disjoint_from_snwW_sub _ _ _ _ _ _ _ _ _ A12 H1 H2)
        (conj (disjoint_from_snwW_sub _ _ _ _ _ _ _ _ _ A13 H1 H2) (disjoint_from_snwW_sub _ _ _ _ _ _ _ _ _ A14 H1 H2)))))))))))))).
Qed.
Lemma appW_snwW_sub : forall spv Fp Dlo Dhi Dlo' Dhi' lo,
  appW (snwW spv Fp Dlo Dhi lo) -> Dlo <= Dlo' -> Dhi' <= Dhi -> Dlo' <= Dhi' -> appW (snwW spv Fp Dlo' Dhi' lo).
Proof.
  intros spv Fp Dlo Dhi Dlo' Dhi' lo H H1 H2 H3. unfold appW, snwW in *.
  repeat match goal with Hc : Forall _ (_ :: _) |- _ => inversion_clear Hc end.
  cbn [fst snd] in *.
  repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
Qed.

(* ================================================================= *)
(** ** part 1b, from +0x74: k2 = MIN(c->n, l) then part 2.  s3 = c->n, a0 = c->s *)
(* ================================================================= *)
Lemma snw1bA : forall RNG (x1 gp tp t0 t1 t2 x11 x12 a3 a4 a5 a6 a7 x20 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (rav spv s0v s1v s2v s3v s4v s5v : word) (j8 : list byte)
    (F : bvmap 5 word) (fc : bv 32) (m0 m : mem)
    (Fp cs cn Dlo Dhi bufp Sa l : Z) (flags mode : word) (wend wpos wbase bsz : Z) (bs junk : list byte) (dn : nat) (lo : Z)
    (SLOs SHIs RLOs RHIs SLOd SHId RLOd RHId : Z),
  let sp := (bv_unsigned spv - 64)%Z in
  rw_cells asegs m sp (snw_frame j8 s5v s4v s3v s2v s1v s0v rav) ->
  rw_cells asegs m Fp (snfile_cells flags wend wpos wbase bufp bsz mode (Fp + 232)) ->
  rw_cells asegs m (Fp + 232) [C8 (Z_to_bv 64 cs); C8 (Z_to_bv 64 cn)] ->
  rw_cells asegs m cs [CB dn junk] -> Z.of_nat dn = cn + 1 ->
  (l = 0 \/ bytes_at asegs m Sa bs) -> zlength bs = l ->
  (0 <= cn) -> (cs + cn + 1 <= 2^47) -> (0 <= bufp < 2^64) -> (0 <= Sa) -> (Sa + l < 2^63) -> (0 <= l) ->
  (Fp + 248 <= 2^47) ->
  stk asegs m lo sp -> (lo + 64 <= bv_unsigned spv) -> (0 <= lo) -> (bv_unsigned spv + SNB_OFF <= Fp) -> mem_inv asegs m ->
  munch (snwW (bv_unsigned spv) Fp Dlo Dhi lo) m0 m -> wmono asegs m0 m ->
  (Fp + 248 <= cs \/ cs + cn + 1 <= Fp - SNB_OFF) -> (bv_unsigned spv <= cs \/ cs + cn + 1 <= lo) -> (Dlo <= cs) -> (cs + cn + 1 <= Dhi) ->
  (l = 0 \/ ((Sa + l <= lo \/ bv_unsigned spv <= Sa) /\ (Sa + l <= Fp - SNB_OFF \/ Fp + 248 <= Sa) /\ (Sa + l <= cs \/ cs + cn + 1 <= Sa))) ->
  (KHIGH <= lo) -> (lo <= sp - 2240) -> (l <= 2^40) -> ashenv m0 -> ashsafe (snwW (bv_unsigned spv) Fp Dlo Dhi lo) ->
  appW (snwW (bv_unsigned spv) Fp Dlo Dhi lo) ->
  snw_src m0 Sa l SLOs SHIs RLOs RHIs ->
  shclean m0 SLOd SHId RLOd RHId -> (SLOd <= cs) -> (cs + cn + 1 <= SHId) -> (SLOd < SHId) ->
  rng RNG lo (bv_unsigned spv - lo) -> rng_aimg RNG -> rng RNG Fp 248 -> rng RNG cs (cn + 1) -> (l = 0 \/ rng RNG Sa l) ->
  rng RNG (shad RLOs) (shad RHIs - shad RLOs) -> rng RNG (shad RLOd) (shad RHId - shad RLOd) ->
  evtF asegs RNG (snw2_post rav spv gp tp s0v s1v s2v s3v s4v s5v s6 s7 s8 s9 s10 s11 F fc Fp cs cn Dlo Dhi bufp Sa l (Z.min cn l) flags mode wend wpos wbase bsz bs dn junk lo m0)
    (MS (mkR x1 (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 l) (Z_to_bv 64 Fp) (Z_to_bv 64 cs) x11 x12 a3 a4 a5 a6 a7
             (Z_to_bv 64 Sa) (Z_to_bv 64 cn) x20 (Z_to_bv 64 (Fp + 232)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrAU.f_sn_write + 0x74)) fc None m (seg_rom asegs)).
Proof.
  intros until RHId. cbv zeta. intros FR FC CKC DST Hdn CH LB Hcn Hhi Hbufp HS HSl Hl HFhi ST LO LO0 SPF MI MU WM DSEP DSEP2 DLO DHI CHSEP
    KH LOD L40 ENV SAFE APW SRCC SHD SD1 SD2 SD3 RSTK RIMG RFC RD RS RSHs RSHd.
  pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
  unfold SNB_OFF in *. unfold zlength in *.
  pose_word_ranges.
  match type of CH with ?T => change T with (hideA T) in CH end.
  match type of CHSEP with ?T => change T with (hideA T) in CHSEP end.
  match type of SRCC with ?T => change T with (hideA T) in SRCC end.
  match type of ENV with ?T => change T with (hideA T) in ENV end.
  match type of SHD with ?T => change T with (hideA T) in SHD end.
  zs. brf K.
  - (* cn <u l : k2 = cn *)
    rewrite (Z.min_l cn l) by lia.
    eapply snw2A; unfold hideA, SNB_OFF in *; try eassumption; try lia.
  - (* k2 = l *)
    zs. rewrite (Z.min_r cn l) by lia.
    eapply snw2A; unfold hideA, SNB_OFF in *; try eassumption; try lia.
Qed.

(* ================================================================= *)
(** ** the whole function *)
(* ================================================================= *)
Definition sn_write_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp cs cn bufp Sa l : Z) (flags mode : word) (wend bsz : Z) (pend bs : list byte) (dn : nat) (junk : list byte) (lo : Z) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    let K := Z.min cn (zlength pend + l) in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 l) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch (snwW (bv_unsigned sp) Fp cs (cs + cn + 1) lo) m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' Fp (snfile_cells flags wend bufp bufp bufp bsz mode (Fp + 232))
    /\ rw_cells asegs m' (Fp + 232) [C8 (Z_to_bv 64 (cs + K)); C8 (Z_to_bv 64 (cn - K))]
    /\ rw_cells asegs m' cs [CB (Z.to_nat K) (firstn (Z.to_nat K) (pend ++ bs)); CB 1 [Z_to_bv 8 0];
                          CB (dn - S (Z.to_nat K)) (skipn (S (Z.to_nat K)) junk)]
    /\ bytes_at asegs m' (Fp - SNB_OFF) pend
    /\ (l = 0 \/ bytes_at asegs m' Sa bs).

(** [sn_write(f, s, l)] in vsnprintf's geometry (DU/Pf/F_sn_write.sn_write_spec), with the memcpy interceptor's premises:
    the lent buffer, the chunk and the destination clean ([shclean]), the runtime cells (ashenv) and the window sn_write
    may change apart from them (ashsafe, appW), 2240 bytes of stack below sn_write's frame, and the footprint *)
Lemma sn_write_specA : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (Fp cs cn bufp Sa l : Z) (flags mode : word) (wend bsz : Z) (pend bs junk : list byte) (dn : nat) (lo : Z)
    (SLOb SHIb RLOb RHIb SLOs SHIs RLOs RHIs SLOd SHId RLOd RHId : Z),
  a0 = Z_to_bv 64 Fp -> a1 = Z_to_bv 64 Sa -> a2 = Z_to_bv 64 l ->
  rw_cells asegs m Fp (snfile_cells flags wend (Fp - SNB_OFF + zlength pend) (Fp - SNB_OFF) bufp bsz mode (Fp + 232)) ->
  rw_cells asegs m (Fp + 232) [C8 (Z_to_bv 64 cs); C8 (Z_to_bv 64 cn)] ->
  rw_cells asegs m cs [CB dn junk] -> Z.of_nat dn = cn + 1 ->
  bytes_at asegs m (Fp - SNB_OFF) pend -> (zlength pend <= 80) ->
  (l = 0 \/ bytes_at asegs m Sa bs) -> zlength bs = l ->
  (0 <= cn) -> (cs + cn + 1 <= 2^47) -> (0 <= bufp < 2^64) -> (0 <= Sa) -> (Sa + l < 2^63) ->
  (Fp + 248 <= 2^47) ->
  stk asegs m lo (bv_unsigned sp) -> (lo + 64 <= bv_unsigned sp) -> (0 <= lo) -> (bv_unsigned sp + SNB_OFF <= Fp) -> mem_inv asegs m ->
  (Fp + 248 <= cs \/ cs + cn + 1 <= Fp - SNB_OFF) -> (bv_unsigned sp <= cs \/ cs + cn + 1 <= lo) ->
  (l = 0 \/ ((Sa + l <= lo \/ bv_unsigned sp <= Sa) /\ (Sa + l <= Fp - SNB_OFF \/ Fp + 248 <= Sa) /\ (Sa + l <= cs \/ cs + cn + 1 <= Sa))) ->
  (KHIGH <= lo) -> (lo <= bv_unsigned sp - 64 - 2240) -> (l <= 2^40) ->
  ashenv m -> ashsafe (snwW (bv_unsigned sp) Fp cs (cs + cn + 1) lo) -> appW (snwW (bv_unsigned sp) Fp cs (cs + cn + 1) lo) ->
  shclean m SLOb SHIb RLOb RHIb -> (SLOb <= Fp - SNB_OFF) -> (Fp - SNB_OFF + 80 <= SHIb) -> (SLOb < SHIb) ->
  snw_src m Sa l SLOs SHIs RLOs RHIs ->
  shclean m SLOd SHId RLOd RHId -> (SLOd <= cs) -> (cs + cn + 1 <= SHId) -> (SLOd < SHId) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG Fp 248 -> rng RNG cs (cn + 1) -> (l = 0 \/ rng RNG Sa l) ->
  rng RNG (Fp - SNB_OFF) 80 ->
  rng RNG (shad RLOb) (shad RHIb - shad RLOb) -> rng RNG (shad RLOs) (shad RHIs - shad RLOs) -> rng RNG (shad RLOd) (shad RHId - shad RLOd) ->
  evtF asegs RNG (sn_write_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp cs cn bufp Sa l flags mode wend bsz pend bs dn junk lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 SN_WRITE) fc None m (seg_rom asegs)).
Proof.
  intros until RHId. intros -> -> -> FC CKC DST Hdn PEND LP CH LB Hcn Hhi Hbufp HS HSl HFhi ST LO LO0 SPF MI DSEP DSEP2 CHSEP
    KH LOD L40 ENV SAFE APW SHB SB1 SB2 SB3 SRCC SHD SD1 SD2 SD3 RSTK RIMG RFC RD RS RBF RSHb RSHs RSHd.
  unfold SN_WRITE, SNB_OFF in *.
  pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
  pose proof (bytes_at_bound _ _ _ _ PEND) as BB.
  pose proof (rw_CB_lengthA _ _ _ _ DST) as LJ.
  unfold zlength in *.
  set (p := Z.of_nat (length pend)) in *.
  pose proof (munch_refl (snwW (bv_unsigned sp) Fp cs (cs + cn + 1) lo) m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  unfold snwW in MU.
  pose_word_ranges.
  match type of CHSEP with ?T => change T with (hideA T) in CHSEP end.
  assert (CHb : hideA (l = 0 \/ bytes_at asegs m Sa bs)) by exact CH. clear CH.
  match type of SRCC with ?T => change T with (hideA T) in SRCC end.
  match type of ENV with ?T => change T with (hideA T) in ENV end.
  match type of SHD with ?T => change T with (hideA T) in SHD end.
  match type of SHB with ?T => change T with (hideA T) in SHB end.
  match type of SAFE with ?T => change T with (hideA T) in SAFE end.
  match type of APW with ?T => change T with (hideA T) in APW end.
  match type of RS with ?T => change T with (hideA T) in RS end.
  unfold snfile_cells in FC.
  destruct (stk_split asegs _ lo (bv_unsigned sp - 64) (bv_unsigned sp) ST ltac:(lia)) as [STlo ST'].
  carve_frame 64%nat ST'.
  do 4 zs.
  do 4 zs.
  do 7 zs.
  zs. replace (Fp - 400 + p - (Fp - 400))%Z with p by lia.
  zs.
  (* the common continuation at +0x74 (part 1b) after the first block, with k1 bytes of the buffer copied *)
  assert (MID : forall (m1 : mem) (y1 y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 x20 y28 y29 y30 y31 : word) (k1 : Z),
    k1 = Z.min cn p ->
    rw_cells asegs m1 (bv_unsigned sp - 64) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk0))))))); C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells asegs m1 Fp (snfile_cells flags wend (Fp - 400 + p) (Fp - 400) bufp bsz mode (Fp + 232)) ->
    rw_cells asegs m1 (Fp + 232) [C8 (Z_to_bv 64 (cs + k1)); C8 (Z_to_bv 64 (cn - k1))] ->
    rw_cells asegs m1 cs [CB (Z.to_nat k1) (firstn (Z.to_nat k1) pend)] ->
    rw_cells asegs m1 (cs + k1) [CB (dn - Z.to_nat k1) (skipn (Z.to_nat k1) junk)] ->
    bytes_at asegs m1 (Fp - 400) pend -> (l = 0 \/ bytes_at asegs m1 Sa bs) ->
    stk asegs m1 lo (bv_unsigned sp - 64) -> mem_inv asegs m1 ->
    munch [(lo, bv_unsigned sp); (Fp + 232, Fp + 248); (cs, cs + cn + 1); (Fp + 40, Fp + 48); (Fp + 56, Fp + 64)]%Z m m1 -> wmono asegs m m1 ->
    evtF asegs RNG (sn_write_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp cs cn bufp Sa l flags mode wend bsz pend bs dn junk lo m)
      (MS (mkR y1 (Z_to_bv 64 (bv_unsigned sp - 64)) gp tp y5 y6 y7 (Z_to_bv 64 l) (Z_to_bv 64 Fp) (Z_to_bv 64 (cs + k1)) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 Sa) (Z_to_bv 64 (cn - k1)) x20 (Z_to_bv 64 (Fp + 232)) s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
          F (Z_to_bv 64 (AddrAU.f_sn_write + 0x74)) fc None m1 (seg_rom asegs))).
  { intros m1 y1 y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 x20 y28 y29 y30 y31 k1 Ek1 FR1 FC1 CK1 DC1 DR1 PEND1 CH1 ST1 MI1 MU1 WM1.
    assert (Hk1 : 0 <= k1 <= cn /\ k1 <= p) by (destruct (Z.min_spec cn p) as [[? E]|[? E]]; rewrite E in Ek1; lia).
    pose proof (rw_CB_lengthA _ _ _ _ DR1) as LR1.
    unfold hideA in SRCC, ENV, SHD, SAFE, APW, CHSEP.
    (* the interceptor's facts, carried to m1 and to the shrunk window *)
    pose proof (ashenv_transport _ _ _ ENV MU1 WM1 SAFE) as ENV1.
    assert (SRCC1 : snw_src m1 Sa l SLOs SHIs RLOs RHIs).
    { destruct SRCC as [L0 | (SHS & S1 & S2 & S3)]; [left; exact L0| right].
      split; [eapply shclean_transport_app; [exact SHS | exact MU1 | exact WM1 | exact APW | lia]|]. split; [exact S1|]. split; [exact S2|exact S3]. }
    pose proof (shclean_transport_app _ _ _ _ _ _ _ SHD MU1 WM1 APW ltac:(lia)) as SHD1.
    pose proof (ashsafe_snwW_sub _ _ _ _ (cs + k1) (cs + cn + 1) _ SAFE ltac:(lia) ltac:(lia)) as SAFE1.
    pose proof (appW_snwW_sub _ _ _ _ (cs + k1) (cs + cn + 1) _ APW ltac:(lia) ltac:(lia) ltac:(lia)) as APW1.
    eapply evtF_mono.
    { eapply (snw1bA RNG y1 gp tp y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 x20 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31 ra sp s0 s1 s2 s3 s4 s5 _ F fc m1 m1
                     Fp (cs + k1) (cn - k1) (cs + k1) (cs + cn + 1) bufp Sa l flags mode wend (Fp - 400 + p) (Fp - 400) bsz bs (skipn (Z.to_nat k1) junk) (dn - Z.to_nat k1)%nat lo
                     SLOs SHIs RLOs RHIs SLOd SHId RLOd RHId).
      (*                      one sentence per tactic over the subgoals (was one 1.96 s sentence) *)
      all: unfold hideA, snwW in *; unfold SNB_OFF.
      all: try eassumption.
      all: try lia.
      all: try apply munch_refl.
      all: try apply wmono_refl.
      all: try (eapply rng_sub'; [exact RD | lia]).
      all: destruct CHSEP as [L0|(C1 & C2 & C3)]; [left; exact L0 | right]; split; [exact C1|]; split; [exact C2 | lia]. }
    cbv beta. intros ms' P. unfold snw2_post, snwW in P. unfold sn_write_post, snwW. unfold SNB_OFF.
    destruct P as (z5 & z6 & z7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & z28 & z29 & z30 & z31 & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & CK2 & DST2 & CH2).
    exists z5, z6, z7, b1, b2, b3, b4, b5, b6, b7, z28, z29, z30, z31, m2. cbv zeta. unfold zlength. fold p.
    set (k2 := Z.min (cn - k1) l) in *.
    assert (Hk2 : 0 <= k2 <= cn - k1 /\ k2 <= l) by (destruct (Z.min_spec (cn - k1) l) as [[? E]|[? E]]; unfold k2; rewrite E; lia).
    assert (EK : Z.min cn (p + l) = k1 + k2).
    { unfold k2. destruct (Z.min_spec cn p) as [[? E]|[? E]]; rewrite E in Ek1; destruct (Z.min_spec (cn - k1) l) as [[? E']|[? E']]; rewrite E';
      destruct (Z.min_spec cn (p + l)) as [[? E'']|[? E'']]; rewrite E''; lia. }
    rewrite EK.
    split; [reflexivity|].
    (*                      the window inclusion needs only Ha and 0 <= k1 (the whole-context lia was 23.6 s) *)
    split. { eapply munch_trans; [exact MU1 |]. eapply munch_weaken; [|exact MU2]. unfold sub_fp. intros a Ha. cbn [outside] in Ha |- *.
             clear - Ha Hk1. lia. }
    split; [eapply wmono_trans; [exact WM1 | exact WM2]|]. split; [exact MI2|]. split; [exact ST2|]. split; [exact FC2|].
    split. { replace (cs + (k1 + k2))%Z with (cs + k1 + k2)%Z by lia. replace (cn - (k1 + k2))%Z with (cn - k1 - k2)%Z by lia. exact CK2. }
    split.
    { assert (DC1' : rw_cells asegs m2 cs [CB (Z.to_nat k1) (firstn (Z.to_nat k1) pend)]).
      { eapply rw_cells_transport; [exact DC1 | exact MU2 | exact WM2 | cbn [disjoint_from cells_size csize Nat.add]].
        (*                      the separation facts only (the whole-context lia was 7.1 s) *)
        clear - DSEP DSEP2 Hk1 Hcn LO SPF. lia. }
      replace (Z.to_nat (k1 + k2)) with (Z.to_nat k1 + Z.to_nat k2)%nat by (clear - Hk1 Hk2; lia).
      rewrite (firstn_app_minA (Z.to_nat p) (Z.to_nat l) (Z.to_nat k1 + Z.to_nat k2) pend bs) by (clear - Hk1 Hk2 LB; lia).
      replace (Nat.min (Z.to_nat k1 + Z.to_nat k2) (Z.to_nat p)) with (Z.to_nat k1) by (clear - Ek1 Hk1 Hk2; lia).
      replace (Z.to_nat k1 + Z.to_nat k2 - Z.to_nat p)%nat with (Z.to_nat k2) by (clear - Ek1 Hk1 Hk2; lia).
      lazymatch goal with |- rw_cells _ _ cs (?c1 :: ?rest) =>
        change (c1 :: rest) with ([] ++ [CB (Z.to_nat k1 + Z.to_nat k2) (firstn (Z.to_nat k1) pend ++ firstn (Z.to_nat k2) bs)] ++ rest) end.
      replace (CB (Z.to_nat k1 + Z.to_nat k2) (firstn (Z.to_nat k1) pend ++ firstn (Z.to_nat k2) bs))
        with (CB (cells_size [CB (Z.to_nat k1) (firstn (Z.to_nat k1) pend); CB (Z.to_nat k2) (firstn (Z.to_nat k2) bs)])
                 (cells_bytes [CB (Z.to_nat k1) (firstn (Z.to_nat k1) pend); CB (Z.to_nat k2) (firstn (Z.to_nat k2) bs)]))
        by (cbn [cells_size cells_bytes csize cbytes app]; rewrite Nat.add_0_r, app_nil_r; reflexivity).
      apply rw_cells_merge. cbn [app].
      apply (proj2 (rw_cells_app asegs _ _ [_] _)). split; [exact DC1'|]. cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r, Z2Nat.id by lia.
      rewrite skipn_skipn in DST2. replace (S (Z.to_nat k2) + Z.to_nat k1)%nat with (S (Z.to_nat k1 + Z.to_nat k2)) in DST2 by (clear - Hk1 Hk2; lia).
      replace (dn - Z.to_nat k1 - S (Z.to_nat k2))%nat with (dn - S (Z.to_nat k1 + Z.to_nat k2))%nat in DST2 by (clear - Hk1 Hk2; lia).
      exact DST2. }
    split. { pose proof (bytes_at_bound _ _ _ _ PEND1) as PB1. eapply bytes_at_transport; [exact PEND1 | exact MU2 | cbn [disjoint_from]; subst p].
             (*                      the separation facts only *)
             clear - LP DSEP SPF Hk1 Hcn. lia. }
    exact CH2. }
  (* from +0x4c with k1 = MIN(c->n, p) in s4: copy the buffered bytes, update the cookie, then MID *)
  assert (MID0 : forall (k1 : Z) (y13 : word), k1 = Z.min cn p ->
    evtF asegs RNG (sn_write_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp cs cn bufp Sa l flags mode wend bsz pend bs dn junk lo m)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 64)) gp tp t0 t1 t2 (Z_to_bv 64 l) (Z_to_bv 64 Fp) (Z_to_bv 64 p) (Z_to_bv 64 (Fp - 400)) (Z_to_bv 64 l) y13 a4 a5 a6 a7
               (Z_to_bv 64 Sa) (Z_to_bv 64 cn) (Z_to_bv 64 k1) (Z_to_bv 64 (Fp + 232)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAU.f_sn_write + 0x4c)) fc None m0 (seg_rom asegs))).
  { intros k1 y13 Ek1.
    assert (Hk1 : 0 <= k1 <= cn /\ k1 <= p) by (destruct (Z.min_spec cn p) as [[? E]|[? E]]; rewrite E in Ek1; lia).
    assert (CH0 : l = 0 \/ bytes_at asegs m0 Sa bs).
    { unfold hideA in CHb, CHSEP. destruct CHb as [L0|CH]; [left; exact L0|]. destruct CHSEP as [L0|(C1 & C2 & C3)]; [left; exact L0|right].
      pose proof (bytes_at_bound _ _ _ _ CH) as CBND.
      eapply bytes_at_transport; [exact CH | exact MU | cbn [disjoint_from]; lia]. }
    clear CHb.
    zs. zs. brf K2.
    - (* k1 = 0 *)
      replace (Z_to_bv 64 cs : word) with (Z_to_bv 64 (cs + k1) : word) by (rewrite K2, Z.add_0_r; reflexivity).
      replace (Z_to_bv 64 cn : word) with (Z_to_bv 64 (cn - k1) : word) by (rewrite K2, Z.sub_0_r; reflexivity).
      eapply (MID m0); try eassumption.
      + rewrite K2, Z.add_0_r, Z.sub_0_r. exact CKC.
      + rewrite K2. cbn [Z.to_nat firstn]. apply (rw_cells_split_CB asegs _ _ [] dn junk [] [0; dn]%nat) in DST; [|cbn; lia].
        cbn [mk_CB_cells app firstn skipn] in DST. apply (proj1 (rw_cells_app asegs _ _ [_] _)) in DST. exact (proj1 DST).
      + rewrite K2, Z.add_0_r. replace (dn - Z.to_nat 0)%nat with dn by lia. exact DST.
    - (* k1 > 0: memcpy(c->s, wbase, k1) *)
      apply (rw_cells_split_CB asegs _ _ [] dn junk [] [Z.to_nat k1; dn - Z.to_nat k1]%nat) in DST; [ | cbn; lia ].
      cbn [mk_CB_cells app] in DST.
      apply (proj1 (rw_cells_app asegs _ _ [_] _)) in DST. destruct DST as [DSTa DSTb]. cbn [cells_size csize Nat.add] in DSTb.
      pose proof (bytes_at_app asegs m0 (Fp - 400) (firstn (Z.to_nat k1) pend) (skipn (Z.to_nat k1) pend)) as BAPP. rewrite firstn_skipn in BAPP.
      destruct (proj1 BAPP PEND) as [SRCa SRCb]. clear BAPP.
      assert (CASES : l = 0 \/ (bytes_at asegs m0 Sa bs /\ (Sa + l <= lo \/ bv_unsigned sp <= Sa) /\ (Sa + l <= Fp - 400 \/ Fp + 248 <= Sa) /\ (Sa + l <= cs \/ cs + cn + 1 <= Sa))%Z).
      { unfold hideA in CHSEP. destruct CHSEP as [L0|(C1 & C2 & C3)]; [left; exact L0|]. destruct CH0 as [L0|CH]; [left; exact L0|right]. split; [exact CH|]. split; [exact C1|]. split; [exact C2|exact C3]. }
      clear CH0 CHSEP.
      unfold hideA in ENV, SHB, SHD, SAFE, APW.
      (*                     speed fix: the two cases as bullets, one sentence per step (was one 9.6 s sentence) *)
      destruct CASES as [L0 | (CH & C1 & C2 & C3)].
      + zs. zs.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
          pose proof (ashenv_transport _ _ _ ENV MU WM SAFE) as ENVc;
          pose proof (shclean_transport_app _ _ _ _ _ _ _ SHB MU WM APW ltac:(lia)) as SHBc;
          pose proof (shclean_transport_app _ _ _ _ _ _ _ SHD MU WM APW ltac:(lia)) as SHDc
        end.
        eapply evtF_cut.
        { eapply (memcpy_callw RNG SLOb SHIb RLOb RHIb SLOd SHId RLOd RHId) with (src := firstn (Z.to_nat k1) pend) (junk := firstn (Z.to_nat k1) junk) (lo := lo);
            [ exact SRCa | rewrite length_firstn; lia | exact DSTa | lia | lia | lia | lia | assumption | lia
            | match goal with H : stk _ _ lo _ |- _ => exact H end | lia | exact KH | exact ENVc
            | exact SHBc | lia | lia | exact SHDc | lia | lia | lia | lia | lia | exact RIMG
            | eapply rng_sub'; [exact RSTK| lia] | eapply rng_sub'; [exact RBF| lia] | eapply rng_sub'; [exact RD| lia]
            | exact RSHb | exact RSHd ]. }
        cbv beta. intros ms' P. unfold memcpy_postv in P.
        destruct P as (x5' & x6' & x7' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28' & x29' & x30' & x31' & m' & -> & MUc & WMc & MIc & STc & DSTa' & SRCa').
        clear SRCa SRCb ENVc SHBc SHDc.
        clear ENV SHB SHD SAFE APW.
        lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m' MUc WMc; clear MUc WMc end.
        fix_ret.
        (* c->s += k1; c->n -= k1 *)
        zs. zs. zs. zs. zs. zs.
        eapply (MID _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k1 Ek1); try eassumption.
        * rewrite Nat.add_0_r in DSTb. rewrite firstn_all2 in DSTb by (rewrite length_skipn, LJ; lia).
          eapply (fun HH => HH). replace (cs + k1)%Z with (cs + Z.of_nat (Z.to_nat k1))%Z by lia. exact DSTb.
        * first [ left; exact L0 | right; match goal with H : bytes_at _ ?mm Sa bs |- bytes_at _ ?mm Sa bs => exact H end ].
      + zs. zs.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
          pose proof (ashenv_transport _ _ _ ENV MU WM SAFE) as ENVc;
          pose proof (shclean_transport_app _ _ _ _ _ _ _ SHB MU WM APW ltac:(lia)) as SHBc;
          pose proof (shclean_transport_app _ _ _ _ _ _ _ SHD MU WM APW ltac:(lia)) as SHDc
        end.
        eapply evtF_cut.
        { eapply (memcpy_callw RNG SLOb SHIb RLOb RHIb SLOd SHId RLOd RHId) with (src := firstn (Z.to_nat k1) pend) (junk := firstn (Z.to_nat k1) junk) (lo := lo);
            [ exact SRCa | rewrite length_firstn; lia | exact DSTa | lia | lia | lia | lia | assumption | lia
            | match goal with H : stk _ _ lo _ |- _ => exact H end | lia | exact KH | exact ENVc
            | exact SHBc | lia | lia | exact SHDc | lia | lia | lia | lia | lia | exact RIMG
            | eapply rng_sub'; [exact RSTK| lia] | eapply rng_sub'; [exact RBF| lia] | eapply rng_sub'; [exact RD| lia]
            | exact RSHb | exact RSHd ]. }
        cbv beta. intros ms' P. unfold memcpy_postv in P.
        destruct P as (x5' & x6' & x7' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28' & x29' & x30' & x31' & m' & -> & MUc & WMc & MIc & STc & DSTa' & SRCa').
        clear SRCa SRCb ENVc SHBc SHDc.
        clear ENV SHB SHD SAFE APW.
        (* the chunk's bytes carried across memcpy's window [(sp - 64 - 2240, sp - 64); (cs, cs + k1)] by hand (C1, C3:
           apart from the stack and the destination), so transport_after_call carries one fact less with two
           disjunctions less in each of its lias *)
        assert (CHm : bytes_at asegs m' Sa bs).
        { eapply bytes_at_transport; [exact CH | exact MUc |]. cbn [disjoint_from]. clear - C1 C3 LOD Hk1 LB. lia. }
        clear CH C1 C3.
        (* the source-vs-buffer separation C2 is not needed across the call (the cookie stores after it need it):
           hidden from transport_after_call's lias, back after it *)
        match type of C2 with ?T => change T with (hideA T) in C2 end.
        lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m' MUc WMc; clear MUc WMc end.
        unfold hideA in C2.
        fix_ret.
        (* c->s += k1; c->n -= k1 *)
        zs. zs. zs. zs. zs. zs.
        eapply (MID _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k1 Ek1); try eassumption.
        * rewrite Nat.add_0_r in DSTb. rewrite firstn_all2 in DSTb by (rewrite length_skipn, LJ; lia).
          eapply (fun HH => HH). replace (cs + k1)%Z with (cs + Z.of_nat (Z.to_nat k1))%Z by lia. exact DSTb.
        * first [ left; exact L0 | right; match goal with H : bytes_at _ ?mm Sa bs |- bytes_at _ ?mm Sa bs => exact H end ]. }
  zs. brf K1.
  - (* cn <u p : k1 = cn *) eapply MID0. rewrite Z.min_l by lia. reflexivity.
  - zs. eapply MID0. rewrite Z.min_r by lia. reflexivity.
Qed.

End CANSEC1.
