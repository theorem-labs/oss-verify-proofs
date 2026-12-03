(* reloc14 77c167b754a39a4915d9f6774e21e18c *)
(* mmap-port (A-RT, handle_no_return,           ): the walk of __asan_handle_no_return ([a1115]) on the set-16 dsl
   ASan image, in the u2h-s16 kit's evt form. asan_inited is 1. PlatformUnpoisonStacks returns 0 at once (its .got
   datum at [a1115] is 1). GetCurrentThread follows the TSD chain (tsd_key_inited, tsd_key 0, musl's
   pthread_getspecific through tp - 88, then ctx + 152) to the thread T. With the page size 4096 (through .got [a1115])
   and T's stack_top_ TOP, the stack from sp's page (bottom) to TOP is unpoisoned: PoisonShadow(bottom, TOP - bottom,
   0) (              , the copy of F_apoison0 for a range above ATOP). Then, when T's fake stack FS (T + 72) is at
   least 2, it gets needs_gc_ = 1 (FakeStack::HandleNoReturn: one byte store at FS + 96).
   r2 (          ,          's        item 3): `TOP <= 2^47` in place of `TOP < 2^47`; the proof is unchanged. *)
(*                     (claim                ; r2 ASan pin         ):         D17b/D6A/AHnrW through relabel_a1 +
   repath_a1 (no           pass); the three code listings (__asan_handle_no_return, PlatformUnpoisonStacks,
   GetCurrentThread) have the 11-15 instruction counts and differ only in pc-relative immediates. By hand, the three
   addresses relabel left without a symbol, by the r2 AddrA name of the data word each load reads:
   PlatformUnpoisonStacks's .got datum 1 (its ld at +0x10) = AddrA.a__ZN6__asan22PlatformUnpoisonStacksEv_1;
   the .rodata word XV (__asan_handle_no_return + 0x3c) = AddrA.a___asan_handle_no_return_1; the .got slot of
   &PageSizeCached (+0x54) = AddrA.a___asan_handle_no_return_2. The shadow constants by name (    forms, as r2
   F_apoison / APoisonStk): kHighMemBeg as (addr! LibA.Shadow.KHIGH) (3 premises and SHR), the shadow offset as
   (addr! LibA.Shadow.KLOW), kHighShadowBeg as (addr! (shad LibA.Shadow.KHIGH)); addr! elaborates to the same literal,
   so the statement's term is unchanged. XV (the .rodata word's DATUM, not an address) keeps its hex form: one
               row. Imports AddrA, LibA.Shadow, AddrEval. No statement change.
       (the         proof ran 83.7 s u, its PoisonShadow call 31 s u in ONE sentence): ahnr_body hides its three
   placement disjunctions (L3 L6 L9) and the fake-stack case (FSC) from lia (hidP), showing FSC before the T + 72 steps,
   L9 in the needs_gc_ store's branch and L3 / L6 at the end; the five client cells at CTX, T and NG cross the
   PoisonShadow call by hand (rw_cells_transport, one case split each), its shadow premise SHW hidden from its post_call
   (given to the spec directly); each call's side-goal dispatch is one sentence per tactic. 19.3 s u, slowest 1.61 u. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import STree AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg AProto ABase F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AKit RtCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_apoison.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require F_ammap. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AsanW Require AModelFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import APoisonStk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(*     (        ): a premise hidden from lia. ahnr_body's three disjunctive placement premises (client memory below KLS
   or above KHIGH, for CTX, T and NG) and its fake-stack case premise make every lia call (zstep's, and each call's
   post_call transport) split 16 ways; the walk hides them and shows them where they are used (the PoisonShadow call's
   shadow transport; the final case split). hidP P is P. *)
Local Definition hidP (P : Prop) : Prop := P.
Arguments hidP : simpl never.
Local Ltac hideP H := let T := type of H in change (hidP T) in H.
Local Ltac unhideP H := unfold hidP in H.

Section CANSEC1. Context {rc : runConstT}.

(** PlatformUnpoisonStacks ([a1115]): the .got datum at [a1115] is 1, so it returns 0 at once *)
Definition pus_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 80, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp).

Lemma pus_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 80 -> ATOP <= lo ->
  ro_cells asegs m AddrA.a__ZN6__asan22PlatformUnpoisonStacksEv_1 [C8 (Z_to_bv 64 1)] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (pus_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f__ZN6__asan22PlatformUnpoisonStacksEv) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros MI ST LO KLO G90 RI RSTK.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  atop_facts. assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 16%nat ST.
  do 3 zstep. do 3 zstep. if_true.
  do 5 zstep. release_frame FR ST (bv_unsigned sp). finish.
Qed.

(** GetCurrentThread ([a1115]): AsanTSDGet (tsd_key_inited 1, tsd_key 0), musl's pthread_getspecific (the TSD array
   at tp - 88, slot 0 = the context CTX), then CTX + 152 = the thread T *)
Definition gct_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (T lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 T) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp).

Lemma gct_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo ATSDv CTX T : Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 -> ATOP <= lo ->
  rw_cells asegs m AddrA.d__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] -> rw_cells asegs m AddrA.d__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m (bv_unsigned tp + -88) [C8 (Z_to_bv 64 ATSDv)] ->
  rw_cells asegs m ATSDv [C8 (Z_to_bv 64 CTX)] -> rw_cells asegs m (CTX + 152) [C8 (Z_to_bv 64 T)] ->
  4096 <= CTX -> CTX + 160 <= ATOP -> 0 <= ATSDv -> ATSDv + 8 <= ATOP -> 0 <= T < 2^64 ->
  88 <= bv_unsigned tp -> bv_unsigned tp <= ATOP ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (bv_unsigned tp + -88) 8 -> rng RNG ATSDv 8 -> rng RNG (CTX + 152) 8 ->
  evtF asegs RNG (gct_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc T lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f__ZN6__asan16GetCurrentThreadEv) fc None m (seg_rom asegs)).
Proof.
  intros until T. intros MI ST LO KLO TK1 TK2 TP88 TS CT C0 C1' A0 A1 T0 TP0 TP1 RI RSTK RTP RATSD RCT.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  atop_facts. assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 8%nat ST.
  do 3 zstep.
  do 4 zstep. if_false.
  do 7 zstep.
  change (bv_unsigned (sx32 (Z_to_bv 64 0))) with 0%Z. rewrite ?Z.shiftl_0_l, ?Zmod_0_l, ?Z.shiftr_0_l, ?Z.add_0_r.
  do 2 zstep.
  zstep. try (if_cases K; zify_cond K; [exfalso; lia|]).
  do 4 zstep. release_frame FR ST (bv_unsigned sp). finish.
Qed.

(** __asan_handle_no_return ([a1115]) *)
Definition XV : Z := 0xaaaaaaaaaaaaaaaa.   (* the rodata word at [a1115] the prologue copies into two locals *)

(* the stack range it unpoisons starts at the page below the ASan frame's sp + 16 *)
Definition hnr_bot (spz : Z) : Z := (spz - 4160) - (spz - 4160) mod 4096.

(* the walk's post: the memory changes in its stack frames, the unpoisoned stack shadow (now zero) and, when the fake
   stack exists (FS >= 2), its needs_gc_ byte NG = FS + 96 (now 1) *)
Definition ahnr_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (B SIZE FS NG lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 160, bv_unsigned sp); (shad B, shad B + shlen SIZE); (NG, NG + 1)] m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' (shad B) [CB (Z.to_nat (shlen SIZE)) (repeat (Z_to_bv 8 0) (Z.to_nat (shlen SIZE)))]
    /\ (FS < 2 /\ rw_cells asegs m' NG [C1 (Z_to_bv 8 0)] \/ 2 <= FS /\ rw_cells asegs m' NG [C1 (Z_to_bv 8 1)]).

Lemma ahnr_body : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : word -> option byte) (lo ATSDv CTX T TOP BOT FS NG B : Z) (junk : list byte),
  B = hnr_bot (bv_unsigned sp) ->
  mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 160 -> ATOP <= lo ->
  rt_inited m ->
  ro_cells asegs m AddrA.a__ZN6__asan22PlatformUnpoisonStacksEv_1 [C8 (Z_to_bv 64 1)] -> ro_cells asegs m AddrA.a___asan_handle_no_return_1 [C8 (Z_to_bv 64 XV)] ->
  rw_cells asegs m AddrA.d__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] -> rw_cells asegs m AddrA.d__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m (bv_unsigned tp + -88) [C8 (Z_to_bv 64 ATSDv)] ->
  rw_cells asegs m ATSDv [C8 (Z_to_bv 64 CTX)] -> rw_cells asegs m (CTX + 152) [C8 (Z_to_bv 64 T)] ->
  rw_cells asegs m AddrA.a___asan_handle_no_return_2 [C8 (Z_to_bv 64 AddrA.d__ZN11__sanitizer14PageSizeCachedE)] -> rw_cells asegs m AddrA.d__ZN11__sanitizer14PageSizeCachedE [C8 (Z_to_bv 64 4096)] ->
  rw_cells asegs m T [C8 (Z_to_bv 64 CTX); C8 (Z_to_bv 64 TOP); C8 (Z_to_bv 64 BOT)] ->
  rw_cells asegs m (T + 40) [C1 (Z_to_bv 8 0)] ->
  rw_cells asegs m (T + 72) [C8 (Z_to_bv 64 FS)] ->
  (FS = 0 \/ (2 <= FS /\ NG = FS + 96)) -> rw_cells asegs m NG [C1 (Z_to_bv 8 0)] ->
  poison_cells m ->
  rw_cells asegs m (shad B) [CB (Z.to_nat (shlen (TOP - B))) junk] ->
  (* the stack: from sp's page (above ATOP) to T's stack_top, at most 64 MiB *)
  0 <= BOT -> BOT < TOP -> TOP mod 4096 = 0 -> TOP <= 2^47 -> ATOP + 8 <= B -> bv_unsigned sp <= TOP -> TOP - B <= 2^26 ->
  (* the cells' places: client memory below ATOP (shadow-clear), or the image *)
  4096 <= CTX -> CTX + 160 <= ATOP -> (CTX + 160 <= KLS \/ (addr! LibA.Shadow.KHIGH) <= CTX) ->
  4096 <= T -> T + 80 <= ATOP -> (T + 80 <= KLS \/ (addr! LibA.Shadow.KHIGH) <= T) ->
  AddrA.img_hi <= NG -> NG + 1 <= ATOP -> (NG + 1 <= KLS \/ (addr! LibA.Shadow.KHIGH) <= NG) ->
  AddrA.img_lo <= ATSDv -> ATSDv + 8 <= AIMG_HI -> AddrA.img_lo + 88 <= bv_unsigned tp -> bv_unsigned tp <= AIMG_HI ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (bv_unsigned tp + -88) 8 -> rng RNG ATSDv 8 -> rng RNG (CTX + 152) 8 -> rng RNG T 80 ->
  rng RNG NG 1 -> rng RNG (shad B) (shlen (TOP - B)) ->
  evtF asegs RNG (ahnr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc B (TOP - B) FS NG lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f___asan_handle_no_return) fc None m (seg_rom asegs)).
Proof.
  intros until junk.
  intros EB MI ST LO KLO INI G90 X10 TK1 TK2 TP88 TS CT PG1 PG2 TH1 TH2 TH3 FSC NGC PC SHW
         G0 G1 G2 G3 G4 G5 G6 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 RI RSTK RTP RATSD RCT RT RNG1 RSH.
  pose proof (munch_refl [(bv_unsigned sp - 160, bv_unsigned sp); (shad B, shad B + shlen (TOP - B)); (NG, NG + 1)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  atop_facts. assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  unfold KLS, AIMG_HI in *.
  hideP L3. hideP L6. hideP L9. hideP FSC.   (*      shown at the PoisonShadow call and at the case split *)
  (* the stack shadow lies in HighShadow, below the stack and apart from the client cells *)
  assert (SHB : shad B = (addr! LibA.Shadow.KLOW) + B / 8 /\ shlen (TOP - B) = (TOP - B) / 8).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; reflexivity. }
  (* B is the page of sp - 4160 *)
  assert (BB : B <= bv_unsigned sp - 4160 /\ bv_unsigned sp - 8256 < B /\ B mod 4096 = 0)
    by (rewrite EB; unfold hnr_bot; Z.div_mod_to_equations; lia).
  assert (SHR : (addr! (shad LibA.Shadow.KHIGH)) <= shad B /\ shad B + shlen (TOP - B) <= (addr! LibA.Shadow.KHIGH) /\ 0 <= shlen (TOP - B)).
  { destruct SHB as [-> ->]. Z.div_mod_to_equations. lia. }
  pose proof ST as ST0.
  carve_frame 56%nat ST0.
  destruct (stk_split _ _ lo (bv_unsigned sp + -80) (bv_unsigned sp + -56) ST0 ltac:(lia)) as [ST1 STP]. clear ST0.
  (* the prologue, asan_inited *)
  do 6 zstep.
  zstep. zstep. zstep. rewrite ?sxb_lit by lia.
  do 3 zstep. first [if_false | (if_cases K0; zify_cond K0; [exfalso; lia|])].
  (* PlatformUnpoisonStacks *)
  zstep.
  call_sp pus_spec.
  all: try eassumption.
  all: try lia.
  all: try (eapply rng_sub'; [exact RSTK | lia]).
  zstep. first [if_false | (if_cases K1; zify_cond K1; [exfalso; lia|])].
  (* two locals := the rodata word *)
  do 4 zstep.
  (* GetCurrentThread *)
  zstep.
  call_sp (gct_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ATSDv CTX T).
  all: try eassumption.
  all: try lia.
  all: try eassumption; try lia.
  all: try (eapply rng_sub'; [exact RSTK | lia]).
  zstep. if_cases K2; zify_cond K2. { exfalso. lia. }
  (* the page size: .got [a1115] holds the cache [a1115], which holds 4096 *)
  do 4 zstep. first [if_true | (if_cases K3; zify_cond K3; [|exfalso; lia])].
  (* AsanThread::stack_top: T + 40 is 0, so it returns TOP when BOT < TOP *)
  zstep. zstep. rewrite ?sxb_lit by lia.
  zstep. zstep. first [if_true | (if_cases K4; zify_cond K4; [|exfalso; lia])].
  do 6 zstep.
  (* bottom = the page below the ASan frame's sp + 16; size = TOP - bottom *)
  do 8 zstep.
  (* the computed values: stack_top returned TOP, bottom is B *)
  replace (BOT <? TOP) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
  change ((0 - 1) mod 18446744073709551616) with 18446744073709551615.
  rewrite land_ones_l by lia.
  rewrite F_ammap.land_align4096 by lia.
  replace (bv_unsigned sp + -64 - 4096 - (bv_unsigned sp + -64 - 4096) mod 4096) with B
    by (rewrite EB; unfold hnr_bot; replace (bv_unsigned sp + -64 - 4096) with (bv_unsigned sp - 4160) by lia; reflexivity).
  (* the size is below 64 MiB + 1: PoisonShadow(B, (size + 7) & [a1115], 0) *)
  do 2 zstep.
  zstep. if_cases K5; zify_cond K5; [| exfalso; try rewrite Z.mod_small in K5 by lia; lia].
  do 6 zstep.
  (* (size + 7) & [a1115] = size, a multiple of 8 below 2^28 *)
  replace (Z.land (TOP - B + 7) 268435448) with (TOP - B).
  2:{ change 268435448 with (281474976710648 mod 2 ^ 28).
      rewrite Bytes.land_mod_pow2_r by lia. rewrite AModelFacts.land_align8_48 by lia.
      Z.div_mod_to_equations. lia. }
  (* PoisonShadow(B, TOP - B, 0), with the runtime cells it reads carried to the current memory *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M _) =>
    assert (PC1 : poison_cells M)
      by (eapply poison_cells_frame; [exact PC | exact MU | exact WM |];
          repeat constructor; cbn [fst]; unfold AIMG_HI; lia) end.
  zstep.
  (*      the client cells at CTX, T and NG cross this call by hand, each with its own placement case split (the call's
     own transport then needs no case split): they are hidden from it, and a footprint witness MUP / WMP (the stack
     below sp and the stack's shadow, which hold the callee's footprint) is carried through the call with the rest *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M _) =>
    pose proof (munch_refl [(lo, bv_unsigned sp); (shad B, shad B + shlen (TOP - B))] M) as MUP;
    pose proof (wmono_refl asegs M) as WMP end.
  hideP CT. hideP TH1. hideP TH2. hideP TH3. hideP NGC. hideP SHW.   (* SHW: the call's own shadow premise *)
  call_sp (poison_shadow_spec0_stk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B (TOP - B) 0).
  all: try (unhideP SHW; exact SHW).
  all: try eassumption.
  all: try reflexivity.
  all: try lia.
  all: try (eapply rng_sub'; [exact RSTK | lia]).
  lazymatch type of MUP with munch ?Wp ?M0 ?M1 =>
    unhideP CT; apply (rw_cells_transport asegs Wp M0 M1 _ _) in CT;
      [ | exact MUP | exact WMP | cbn [disjoint_from]; simpl_sizes; unhideP L3; destruct L3; lia ];
    unhideP TH1; apply (rw_cells_transport asegs Wp M0 M1 _ _) in TH1;
      [ | exact MUP | exact WMP | cbn [disjoint_from]; simpl_sizes; unhideP L6; destruct L6; lia ];
    unhideP TH2; apply (rw_cells_transport asegs Wp M0 M1 _ _) in TH2;
      [ | exact MUP | exact WMP | cbn [disjoint_from]; simpl_sizes; unhideP L6; destruct L6; lia ];
    unhideP TH3; apply (rw_cells_transport asegs Wp M0 M1 _ _) in TH3;
      [ | exact MUP | exact WMP | cbn [disjoint_from]; simpl_sizes; unhideP L6; destruct L6; lia ];
    unhideP NGC; apply (rw_cells_transport asegs Wp M0 M1 _ _) in NGC;
      [ | exact MUP | exact WMP | cbn [disjoint_from]; simpl_sizes; unhideP L9; destruct L9; lia ]
  end.
  clear MUP WMP.
  (* GetCurrentThread again *)
  zstep.
  call_sp (gct_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ATSDv CTX T).
  all: try eassumption.
  all: try lia.
  all: try eassumption; try lia.
  all: try (eapply rng_sub'; [exact RSTK | lia]).
  zstep. if_cases K6; zify_cond K6. { exfalso. lia. }
  (* T + 40 is 0 *)
  zstep. rewrite ?sxb_lit by lia.
  zstep. first [if_false | (if_cases K7; zify_cond K7; [exfalso; lia|])].
  (* T + 72: the fake stack FS; a0 := FS when FS >= 2, else 0 *)
  unhideP FSC.   (* the steps below fold a0's mask by FS's case *)
  zstep. zstep. zstep. zstep.
  destruct FSC as [FS0 | (FS2 & ENG)].
  - (* no fake stack yet: a0 = 0, HandleNoReturn is skipped *)
    subst FS. rewrite Z.land_0_r. change (Z.b2z (0 <? 2) + -1) with 0.
    zstep. first [if_true | (if_cases K8; zify_cond K8; [|exfalso; lia])].
    do 7 zstep.
    lazymatch goal with H : stk _ _ lo (bv_unsigned sp + -80) |- _ => pose proof (stk_merge _ _ _ _ _ H STP ltac:(lia)) as STm; clear H STP end.
    release_frame FR STm (bv_unsigned sp).
    unhideP L3. unhideP L6. unhideP L9.
    finish2.
    all: try (left; split; [lia | eassumption]).
  - (* FakeStack::HandleNoReturn: needs_gc_ := 1 *)
    subst NG. replace (FS <? 2) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
    change ((0 + -1) mod 18446744073709551616) with 18446744073709551615. rewrite land_ones_l by lia.
    unhideP L9.   (* the store at NG keeps the stack's zeroed shadow *)
    zstep. first [if_false | (if_cases K8; zify_cond K8; [exfalso; lia|])].
    zstep. zstep. zstep. zstep.
    do 7 zstep.
    lazymatch goal with H : stk _ _ lo (bv_unsigned sp + -80) |- _ => pose proof (stk_merge _ _ _ _ _ H STP ltac:(lia)) as STm; clear H STP end.
    release_frame FR STm (bv_unsigned sp).
    unhideP L3. unhideP L6.
    finish2.
    all: try (right; split; [lia | eassumption]).
Qed.

End CANSEC1.
