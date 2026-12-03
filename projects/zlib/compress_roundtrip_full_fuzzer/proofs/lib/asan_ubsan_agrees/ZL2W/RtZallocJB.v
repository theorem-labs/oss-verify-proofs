(* B14 combined 1.4 (                       ,           s1;        's HARNESS rule, +0x5c, checked by instruction):
   rt_zalloc is at         (1.3.1:        ; `84cf8: add sp,sp,-16`) and its malloc returns to         (1.3.1:        ;
   `84d14:            `), so [RAZ : In         ALLOC_RAS] (        is in my B RT_iface's ALLOC_RAS).  Nothing else
   changed: the proof reads rt_zalloc's address from UB_rt_alloc. *)
(** * ZL2W.RtZallocJB — RT-both (image B) twin of ZL2W.RtZallocJ (       ,           ;           s1): the same proof over UB_rt_alloc (rt_zalloc at        , malloc return        ; 1.3.1:         /        ),       and W5E.  RtZallocJ's header follows.
    ZL2W.RtZallocJ — the round trip's rt_zalloc (       ) at J (g-residue,                  ; the AX init / end
      twins, step 1).  NEW.
    mmap-port's W5AR/A/ZAr_rtzalloc.rtzalloc_proof walked rt_zalloc at cps:           's UA_rt_alloc segment 1 (the
    16-byte frame, n = items * size), RT_iface's malloc_contract, segment 2 (the return).  This is the same walk at
          's JM: the segments by JM_evt, the malloc call by JM_bind on the CORE contract MALLC (      's
    W5D/MallocCoreJ.malloc_coreJ at RMSA.a_malloc_k:             's J wrapper, a Section hypothesis here), against
    the model act RMSA.zalloc_sA (g_malloc_sA's a_malloc_k, then the Some arm).  The post is malloc_post's at the
    model's level: the returned pair (bA p, p), the runtime state with (p, n) live, the stdout state kept.
    Premises beyond malloc's, as the donor's: the 16-byte frame below sp, the frame-pointer chain stopping at once
    ([s0 < sp - 16]) and [RAZ : In         ALLOC_RAS] (B 1.4). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA ITree Nodes RzCPS Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim Canon Stdio Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB U_rt_zalloc UB_rt_alloc.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.

Section ZAJ.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis RAZ : In 0x85474 ALLOC_RAS.
(** the malloc core at J (            's wrapper,       's statement) *)
Hypothesis MALLC : malloc_coreJ step nexit silent MR RT ps_so RMSA.a_malloc_k.

Local Notation JMs := (JM step nexit silent MR RT (St := PState)).

(** the post: malloc_post at the model's level, the result the harness's pointer pair *)
Definition zallocJ_post (Σ : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
    (n lo : Z) (m : mem) (st : PState) : gptr -> PState -> rts RT -> machine_state -> Prop :=
  fun q st' Σ' ms' => exists (p : Z) (m' : mem),
    q = (RMSA.bA p, p)
    /\ ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m' ms'
    /\ rt_after RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m'
    /\ wr_at asegs m' p n /\ acc asegs m' p n
    /\ rt_live RT Σ' = (p, n) :: rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
    /\ rt_vsh RT Σ' = rt_vsh RT Σ /\ rt_credit RT Σ' = rt_credit RT Σ - mcost n
    /\ 0 < p /\ p mod 16 = 0 /\ p + n < USTACK_TOP
    /\ ps_so st' = ps_so st.

Theorem rtzallocJ :
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (nz n lo : Z),
  (if nz =? 0 then 1 else nz) = n -> 1 <= n <= 2 ^ 30 -> U_rt_zalloc.rt_zalloc_n a1 a2 = n ->
  tp = Z_to_bv 64 TP_A ->
  Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX -> mcost n <= rt_credit RT Σ ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> lo + RT_STACK + 16 <= bv_unsigned sp ->
  bv_unsigned s0 < bv_unsigned sp - 16 ->
  JMs (RMSA.zalloc_sA nz) st (zallocJ_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m st) Σ
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              RtImageB.rtb_zalloc_entry m).
Proof.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st nz n lo.
  intros HNZ HN HZN HTP LIVB CRED ART0 MI0 COK LOR S0L.
  pose proof COK as (STK0 & LOW & LRT & SPT & SPA). pose proof STK0 as (LO0 & _).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP.
  remember (bv_unsigned sp) as sp_ eqn:Esp.
  assert (ESP : sp = wz sp_) by (rewrite Esp; symmetry; apply Z_to_bv_bv_unsigned).
  unfold RT_STACK, USTACK_TOP in *.
  (* rt_zalloc to its malloc call *)
  pose proof (UB_rt_alloc.rtb_zalloc_s1_proof ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m lo ltac:(rewrite <- Esp; exact STK0) ltac:(rewrite <- Esp; lia) MI0) as W.
  eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W.
  intros ms1 (a1' & a2' & jk & m1 & -> & FR1 & STK1 & MU1 & WM1 & MI1).
  rewrite <- Esp in FR1, STK1, MU1. rewrite <- Esp.
  assert (WC1 : wclient [(sp_ - 16, sp_)] (rt_live RT Σ) (rt_frames RT Σ) lo).
  { apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  pose proof (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1 WC1) as ART1.
  assert (EU16 : bv_unsigned (wz (sp_ - 16)) = sp_ - 16) by (apply unsigned_lit; lia).
  (* the model: zalloc_sA = g_malloc_sA, then the Some arm; g_malloc_sA = a_malloc_k, then Some (bA p, p) *)
  unfold RMSA.zalloc_sA, RMSA.g_malloc_sA. rewrite HNZ.
  apply JM_bind_assoc.
  (* malloc *)
  pose proof (MALLC Σ (wz UB_rt_alloc.rtb_zalloc_ret1) (wz (sp_ - 16)) gp tp t0 t1 t2 s0 s1 (wz (U_rt_zalloc.rt_zalloc_n a1 a2))
             a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 st n lo) as HM.
  eapply (JM_bind step nexit silent MR RT).
  { unfold entry_st, UB_rt_alloc.rtb_zalloc_ret1, RtImageB.rtb_malloc, e_malloc in *.
    apply HM.
    - exact HN.
    - rewrite HZN. reflexivity.
    - exact HTP.
    - exact LIVB.
    - exact CRED.
    - exact ART1.
    - exact MI1.
    - unfold call_ok. rewrite EU16. split; [exact STK1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|].
      split; [lia|]. clear - SPA. Z.div_mod_to_equations. lia.
    - unfold unwind_ok. rewrite EU16. rewrite unsigned_lit by lia. split; [exact RAZ| left; lia]. }
  clear HM. intros p st2 Σ1 ms2 (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & WR2 & ACC2 & LV1 & FRS1 & SP1 & VSH1 & CR1
                                 & P0 & P16 & PT & SO2).
  destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
  rewrite EU16 in ST2, PRES2.
  rewrite (ret_pc_even UB_rt_alloc.rtb_zalloc_ret1) by (unfold UB_rt_alloc.rtb_zalloc_ret1; solve [lia | reflexivity]).
  assert (FR2 : rw_cells asegs m2 (sp_ - 16) [CB 8 jk; C8 ra]).
  { assert (KEEP2 : forall P : Z -> Prop, (forall x, P x -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ - 16) x) -> agree_on P m1 m2)
      by (intros P HP; exact (agree_of_pres _ _ _ _ _ _ PRES2 HP)).
    apply (rw_cells_agree_nw asegs m1 m2 _ _ FR1). apply KEEP2. intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    left. unfold USTACK_TOP in *. lia. }
  (* rt_zalloc's return *)
  pose proof (UB_rt_alloc.rtb_zalloc_s2_proof (wz UB_rt_alloc.rtb_zalloc_ret1) (wz (sp_ - 16)) gp tp u0 u1 u2 s0 s1 (wz p)
                b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 ra jk F2 fc m2 lo
                ltac:(rewrite EU16; exact ST2) ltac:(rewrite EU16; lia) ltac:(rewrite EU16; exact FR2)
                ltac:(unfold USTACK_TOP in PT; rewrite unsigned_lit by lia; lia) MI2) as W.
  eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W.
  intros ms3 (-> & ST3).
  rewrite EU16 in ST3. replace (sp_ - 16 + 16) with sp_ in ST3 by lia.
  apply JM_retb. cbn beta iota.
  apply JM_ret. unfold zallocJ_post. rewrite <- Esp.
  exists p, m2. split; [reflexivity|].
  split.
  { unfold ret_st. do 15 eexists. rewrite EU16. replace (sp_ - 16 + 16) with sp_ by lia. rewrite <- ESP. reflexivity. }
  split; [split; [exact ART2| split; [exact MI2| split; [exact (wmono_trans _ _ _ _ WM1 WM2)| exact ST3]]]|].
  split.
  { intros a Ha.
    rewrite (PRES2 a) by (apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| auto| auto| lia]).
    apply MU1. pose proof (aclient_low RT AF Σ m sp_ lo _ ART0 LOW Ha) as AL. cbn [outside]. split; [lia| exact I]. }
  split; [exact WR2|]. split; [exact ACC2|].
  split; [exact LV1|]. split; [exact FRS1|]. split; [exact SP1|]. split; [exact VSH1|]. split; [exact CR1|].
  split; [exact P0|]. split; [exact P16|]. split; [exact PT| exact SO2].
Qed.
End ZAJ.
