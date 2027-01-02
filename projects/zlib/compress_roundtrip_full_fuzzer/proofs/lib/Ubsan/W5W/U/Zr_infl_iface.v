(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5W (pc-inflate           , the UBSan bridge,                s1): the U twin of                       md5                                  by                    (module paths to W5W / W5V / W5U, RtImageU, heap floor        , allocator words         /        ), then by hand where marked [U]. *)
(* unit-d           , W5 §1: inflate on a harness stream, the statement. The window allocation goes through rt_zalloc
   and M1's effects ([zalloc_s'] then an [mpick] of the window's junk, RtMSpec's inflate arm on its Some branch,
   verbatim over Zs_rtz's primed effects); the post is W5's inflate post (Zg_zlib_iface.inflate_postG) with the new
   window at the address M1 names. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Malloc ubsan_halts.Spec.Stdio ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZHarness
  ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZTarget ubsan_halts.Spec.Target ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zs_rtz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.Inflate ubsan_halts.Z.HarnessSmall ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation psegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** M1's window grant: the window through rt_zalloc, then its junk *)
Definition infl_allocR : Monad.M PState (option (zgptr * list Z)) :=
  Monad.mbind (zalloc_s' 32768) (fun g => Monad.mbind (Monad.mpick 32768) (fun wj => Monad.mret (Some (g, wj)))).

Section Api.
Variable R : zreps.

(** W5's inflate post, the new window (if any) at the address M1's grant names *)
Definition inflate_postGR (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S C U : Z) (comprc uc : list Z) (is : IS the_zapi) (ain no aout : Z)
    (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) (lo B : Z) (canary : word) (m : mem)
    (r : option (zgptr * list Z)) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' p1' p2' ni',
    let rb := option_map (fun g => fst (fst g)) r in
    let Aw' := match r with Some g => snd (fst g) | None => Aw end in
    let '(is', ai', ao', bs, rc) := i_inflate the_zapi comprc is ain aout (i_okG comprc is ain aout w rb) in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ lx_post_env m m' s s' (iblocks (i_windowG comprc is ain aout w rb) Aw' sp_ As) LB sp tp B lo canary
                   [(S, S + ZS_SIZEOF); (U + no, U + no + aout)] fc'
    /\ a0 = wint rc
    /\ rw_cells psegs m' S (zs_pub ni' ai' (i_total_in the_zapi is') (U + no + zlength bs) ao' (i_total_out the_zapi is') p1' p2')
    /\ (rc = Z_OK -> ni' = C + i_total_in the_zapi is')
    /\ zr_i R m' S (iblocks (i_windowG comprc is ain aout w rb) Aw' sp_ As) is'
    /\ u8arr psegs m' U (to_bytes (zstore uc no bs)).

(** without a grant the two posts agree (no new block, the old window at its address) *)
Lemma postGR_of_postG_None : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S C U comprc uc is ain no aout w Aw sp_ As
                                    lo B canary m s' ms',
  inflate_postG R ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S C U comprc uc is ain no aout w Aw sp_ As lo B canary m None s' ms' ->
  inflate_postGR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S C U comprc uc is ain no aout w Aw sp_ As lo B canary m None s' ms'.
Proof.
  intros until ms'. intros H. unfold inflate_postG in H. unfold inflate_postGR. cbn [option_map].
  destruct H as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc' & m' & p1' & p2' & Aw' & ni' & H).
  exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc', m', p1', p2', ni'.
  destruct (i_inflate the_zapi comprc is ain aout (i_okG comprc is ain aout w None)) as [[[[is' ai'] ao'] bs] rc].
  destruct H as (EMS & ENV & HAW & EA0 & PUB & NI & ZR & UA).
  assert (EW : iblocks (i_windowG comprc is ain aout w None) Aw' sp_ As = iblocks (i_windowG comprc is ain aout w None) Aw sp_ As).
  { unfold i_windowG. destruct (i_wantsG comprc is ain aout w); [reflexivity|].
    destruct w as [wp|]; [rewrite (HAW ltac:(discriminate)); reflexivity| reflexivity]. }
  rewrite EW in ENV, ZR.
  repeat (split; [assumption|]). assumption.
Qed.

(** inflate(strm, Z_NO_FLUSH) on a harness stream: the program is M1's window grant when the call asks for one *)
Definition inflate_stmtGR : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S C U cl size : Z) (comprc uc : list Z) (is : IS the_zapi) (ain no aout : Z)
         (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  lx_env m s (iblocks w Aw sp_ As) LB sp tp B lo errv canary ->
  rw_cells psegs m S (zs_pub (C + i_total_in the_zapi is) ain (i_total_in the_zapi is) (U + no) aout (i_total_out the_zapi is) p1 p2) ->
  zr_i R m S (iblocks w Aw sp_ As) is ->
  (exists b, In b LB /\ blk_addr b = C /\ blk_size b = cl) -> u8arr psegs m C (to_bytes comprc) -> zlength comprc = cl ->
  Forall (fun c => 0 <= c < 256) comprc ->
  (exists b, In b LB /\ blk_addr b = U /\ blk_size b = size) -> u8arr psegs m U (to_bytes uc) -> zlength uc = size ->
  0 <= i_total_in the_zapi is -> 0 <= ain -> i_total_in the_zapi is + ain <= cl -> ain < 2^31 ->
  0 <= no -> 0 <= aout -> no + aout <= size -> aout < 2^31 ->
  0 <= i_total_out the_zapi is -> i_total_out the_zapi is + aout < 2^63 ->
  (U + size <= C \/ C + cl <= U) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_INFLATE_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wz Z_NO_FLUSH ->
  Monad.implM psegs (if i_wantsG comprc is ain aout w then infl_allocR else Monad.mret None) s
        (inflate_postGR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S C U comprc uc is ain no aout w Aw sp_ As lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATE) fc None m (seg_rom psegs)).
End Api.
End WithCeiling0.
