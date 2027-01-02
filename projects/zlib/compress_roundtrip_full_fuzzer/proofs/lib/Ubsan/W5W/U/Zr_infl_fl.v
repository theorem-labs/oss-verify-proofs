(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5W (pc-inflate           , the UBSan bridge,                s1): the U twin of                    md5                                  by                    (module paths to W5W / W5V / W5U, RtImageU, heap floor        , allocator words         /        ), then by hand where marked [U]. *)
(* W5N (                  , N4: inflate at every window 8..15 and the header window 0): copy of                    md5                                 ; module paths of the copied set moved to W5N (                  ). N4's window edits are marked [N4]. *)
(* [W6 into W5N]                     g-residue's w6-r1 change for this file merged by                     and                 (flush 0..6). *)
(* unit-d           , W5 §1 / N2 (         ): inflate on a harness stream at any flush 0..4 (Z_NO_FLUSH, PARTIAL,
   SYNC, FULL, FINISH). W5's walk pieces and arms are already generic in the flush (Zg_infl_arms_have.arms_okg_of at
   0 <= flush <= 4); only W5's API (ZApiInst.zi_inflate / Zg_zlib_iface.zi_wantsG) and its top level fix Z_NO_FLUSH.
   These are the API at a flush [fl], their step lemma (Zg_inflate_glue.zi_stepG's proof at [fl]; IREL_step is generic),
   and the statement inflate_stmtGR_fl (Zr_infl_iface's at [fl]). At fl = Z_NO_FLUSH each is W5's by reflexivity. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_top_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_inflate_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_inflate_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.HarnessSmall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefZApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeTY2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.RefInflateEqS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflate_runA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.InflateFrameIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.RefInflateEqB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_infl_defs.k1i_isep_fast
    | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_infl_defs.k1i_side
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I |
                    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_infl_defs.k1i_isep_fast
                    | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_infl_defs.k1i_side |
                    lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_infl_defs.isep ]
                    ]
        | lia ].
Local Notation psegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi.

(** ** W5's inflate API at a flush *)
Definition zi_inflate_fl (fl : Z) (c : list Z) (x : istream) (ain aout : Z) (ok : bool) : istream * Z * Z * list Z * Z :=
  let zc := zi_zcall c x ain aout in
  let '((s', zr), _) := inflate_p (wans ok) (iz_s x) zc fl in
  (mkIZ s' (zr_strm zr), ZIface.zlength (zc_input zc) - zr_consumed zr, aout - ZIface.zlength (zr_output zr), zr_output zr, zr_rc zr).

Definition zi_wantsG_fl (fl : Z) (c : list Z) (x : istream) (ain aout : Z) : bool :=
  snd (inflate_p (wans true) (iz_s x) (zi_zcall c x ain aout) fl).

Definition i_wantsG_fl (fl : Z) (comprc : list Z) (is : istream) (ain aout : Z) (w : option bptr) : bool :=
  zi_wantsG_fl fl comprc is ain aout && (match w with None => true | Some _ => false end).
Definition i_okG_fl (fl : Z) (comprc : list Z) (is : istream) (ain aout : Z) (w r : option bptr) : bool :=
  if i_wantsG_fl fl comprc is ain aout w then (match r with Some _ => true | None => false end) else true.
Definition i_windowG_fl (fl : Z) (comprc : list Z) (is : istream) (ain aout : Z) (w r : option bptr) : option bptr :=
  if i_wantsG_fl fl comprc is ain aout w then r else w.

Lemma zi_inflate_fl_0 : zi_inflate_fl Z_NO_FLUSH = zi_inflate.
Proof. reflexivity. Qed.
Lemma zi_wantsG_fl_0 : zi_wantsG_fl Z_NO_FLUSH = zi_wantsG.
Proof. reflexivity. Qed.

Lemma zi_stepG_fl : forall fl s_a x comprc ain aout gw ok,
  IREL s_a x -> ATY s_a -> ZC (zi_zcall comprc x ain aout) ->
  let zc := zi_zcall comprc x ain aout in
  let r_a := inflate_p (wans_g gw ok) s_a zc fl in
  let zr := snd (fst r_a) in
  exists s_c', zi_inflate_fl fl comprc x ain aout ok = (mkIZ s_c' (zr_strm zr), ZIface.zlength (zc_input zc) - zr_consumed zr, aout - ZIface.zlength (zr_output zr), zr_output zr, zr_rc zr)
               /\ IREL (fst (fst r_a)) (mkIZ s_c' (zr_strm zr)) /\ ATY (fst (fst r_a))
               /\ zi_wantsG_fl fl comprc x ain aout = snd (inflate_p (wans_g gw true) s_a zc fl).
Proof.
  intros fl s_a x comprc ain aout gw ok HI HA HZ. cbv zeta.
  pose proof (IREL_step s_a x (zi_zcall comprc x ain aout) gw ok fl HI HZ) as (E1 & _ & E3). cbv zeta in E1, E3.
  pose proof (IREL_step s_a x (zi_zcall comprc x ain aout) gw true fl HI HZ) as (_ & E2' & _). cbv zeta in E2'.
  unfold zi_inflate_fl, zi_wantsG_fl.
  destruct (inflate_p (wans ok) (iz_s x) (zi_zcall comprc x ain aout) fl) as [[s_c' zr_c] ask_c] eqn:EC. cbn [fst snd] in E1, E3.
  exists s_c'. rewrite <- E1. split; [reflexivity|]. split; [rewrite E1; exact E3|]. split; [|symmetry; exact E2'].
  destruct HI as (_ & _ & INVa & _).
  pose proof (inflate_p_pure (wans_g gw ok) s_a (zi_zcall comprc x ain aout) fl (RefInflateSafeS2.INV_check _ INVa)) as PP.
  destruct (fst (inflate_p (wans_g gw ok) s_a (zi_zcall comprc x ain aout) fl)) as [sa' zra] eqn:EA. cbn [fst].
  exact (inflate_aty s_a _ _ _ sa' zra INVa HA PP).
Qed.

(** [N4] the stream's window size: 1 << wbits of its inflate state *)
Definition i_wsz (x : istream) : Z := iwsz (iz_s x).

(** [N4] the window size of the stream after the call: the window grant's size. At windows 8..15 it is the stream's
    own; at the header window 0 the zlib header sets wbits during the call, and the grant follows *)
Definition i_wszG_fl (fl : Z) (comprc : list Z) (is : istream) (ain aout : Z) : Z :=
  i_wsz (fst (fst (fst (fst (zi_inflate_fl fl comprc is ain aout true))))).

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** [N4] M1's window grant at the stream's window size (Zr_infl_iface.infl_allocR at 32768) *)
Definition infl_allocN (n : Z) : Monad.M PState (option (zgptr * list Z)) :=
  Monad.mbind (zalloc_s' n) (fun g => Monad.mbind (Monad.mpick n) (fun wj => Monad.mret (Some (g, wj)))).
Lemma infl_allocN_15 : infl_allocN 32768 = infl_allocR.
Proof. reflexivity. Qed.

Section Api.
Variable R : zreps.

(** Zr_infl_iface's post at flush [fl] *)
Definition inflate_postGR_fl (fl : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S C U : Z) (comprc uc : list Z) (is : istream) (ain no aout : Z)
    (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) (lo B : Z) (canary : word) (m : mem)
    (r : option (zgptr * list Z)) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' p1' p2' ni',
    let rb := option_map (fun g => fst (fst g)) r in
    let Aw' := match r with Some g => snd (fst g) | None => Aw end in
    let '(is', ai', ao', bs, rc) := zi_inflate_fl fl comprc is ain aout (i_okG_fl fl comprc is ain aout w rb) in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ lx_post_env m m' s s' (iblk_list (i_windowG_fl fl comprc is ain aout w rb) Aw' (i_wsz is') sp_ As) LB sp tp B lo canary
                   [(S, S + ZS_SIZEOF); (U + no, U + no + aout)] fc'
    /\ a0 = wint rc
    /\ rw_cells psegs m' S (zs_pub ni' ai' (i_total_in the_zapi is') (U + no + zlength bs) ao' (i_total_out the_zapi is') p1' p2')
    /\ (rc = Z_OK -> ni' = C + i_total_in the_zapi is')
    /\ zr_i R m' S (iblk_list (i_windowG_fl fl comprc is ain aout w rb) Aw' (i_wsz is') sp_ As) is'
    /\ u8arr psegs m' U (to_bytes (zstore uc no bs)).

(** W5's inflate post (Zg_zlib_iface.inflate_postG) at flush [fl], the window address an existential *)
Definition inflate_postG_fl (fl : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S C U : Z) (comprc uc : list Z) (is : istream) (ain no aout : Z)
    (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) (lo B : Z) (canary : word) (m : mem)
    (r : option bptr) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' p1' p2' Aw' ni',
    let '(is', ai', ao', bs, rc) := zi_inflate_fl fl comprc is ain aout (i_okG_fl fl comprc is ain aout w r) in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ lx_post_env m m' s s' (iblk_list (i_windowG_fl fl comprc is ain aout w r) Aw' (i_wsz is') sp_ As) LB sp tp B lo canary
                   [(S, S + ZS_SIZEOF); (U + no, U + no + aout)] fc'
    /\ (w <> None -> Aw' = Aw)
    /\ a0 = wint rc
    /\ rw_cells psegs m' S (zs_pub ni' ai' (i_total_in the_zapi is') (U + no + zlength bs) ao' (i_total_out the_zapi is') p1' p2')
    /\ (rc = Z_OK -> ni' = C + i_total_in the_zapi is')
    /\ zr_i R m' S (iblk_list (i_windowG_fl fl comprc is ain aout w r) Aw' (i_wsz is') sp_ As) is'
    /\ u8arr psegs m' U (to_bytes (zstore uc no bs)).

Lemma postGR_fl_of_postG_fl_None : forall fl ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S C U comprc uc is ain no aout
                                          w Aw sp_ As lo B canary m s' ms',
  inflate_postG_fl fl ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S C U comprc uc is ain no aout w Aw sp_ As lo B canary m None s' ms' ->
  inflate_postGR_fl fl ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S C U comprc uc is ain no aout w Aw sp_ As lo B canary m None s' ms'.
Proof.
  intros until ms'. intros H. unfold inflate_postG_fl in H. unfold inflate_postGR_fl. cbn [option_map].
  destruct H as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc' & m' & p1' & p2' & Aw' & ni' & H).
  exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc', m', p1', p2', ni'.
  destruct (zi_inflate_fl fl comprc is ain aout (i_okG_fl fl comprc is ain aout w None)) as [[[[is' ai'] ao'] bs] rc].
  destruct H as (EMS & ENV & HAW & EA0 & PUB & NI & ZR & UA).
  assert (EW : iblk_list (i_windowG_fl fl comprc is ain aout w None) Aw' (i_wsz is') sp_ As
               = iblk_list (i_windowG_fl fl comprc is ain aout w None) Aw (i_wsz is') sp_ As).
  { unfold i_windowG_fl. destruct (i_wantsG_fl fl comprc is ain aout w); [reflexivity|].
    destruct w as [wp|]; [rewrite (HAW ltac:(discriminate)); reflexivity| reflexivity]. }
  rewrite EW in ENV, ZR.
  repeat (split; [assumption|]). assumption.
Qed.

(** inflate(strm, fl) on a harness stream, 0 <= fl <= 6 (W6: Z_BLOCK and Z_TREES too): the program is M1's window
    grant when the call asks *)
Definition inflate_stmtGR_fl : Prop :=
  forall (fl : Z) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S C U cl size : Z) (comprc uc : list Z) (is : istream) (ain no aout : Z)
         (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  0 <= fl <= 6 ->   (* [W6 into W5N] was 0 <= fl <= 4 *)
  lx_env m s (iblk_list w Aw (i_wsz is) sp_ As) LB sp tp B lo errv canary ->
  rw_cells psegs m S (zs_pub (C + i_total_in the_zapi is) ain (i_total_in the_zapi is) (U + no) aout (i_total_out the_zapi is) p1 p2) ->
  zr_i R m S (iblk_list w Aw (i_wsz is) sp_ As) is ->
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
  a0 = wz S -> a1 = wz fl ->
  Monad.implM psegs (if i_wantsG_fl fl comprc is ain aout w then infl_allocN (i_wszG_fl fl comprc is ain aout) else Monad.mret None) s
        (inflate_postGR_fl fl ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S C U comprc uc is ain no aout w Aw sp_ As lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATE) fc None m (seg_rom psegs)).
End Api.
End WithCeiling0.
