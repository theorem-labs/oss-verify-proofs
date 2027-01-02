(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5W (pc-inflate           , the UBSan bridge,                s1): the U twin of                    md5                                  by                    (module paths to W5W / W5V / W5U, RtImageU, heap floor        , allocator words         /        ), then by hand where marked [U]. *)
(* W5N (                  , the iinit re-point,           s3): twin of unit-d's                    md5                                 ; copied, then N4's window size by hand; module paths of W5N's files and twins moved W5R / W6 -> W5N (                     ). Edits marked [RG]. *)
(* unit-d            (W6 restate,          ): copy of                    md5                                  by                   ; module paths of the W6 cone moved W5R -> W6 (1 refs); flush bound 0..4 -> 0..6 (2). *)
(* unit-d            (M0 inflate / the streaming bridge): W5R's inflate API and statement in REGION form. The input is
   the bytes inp at next_in P, the output room's present bytes old at Q (Zr_infl_fl's form is W5's harness shape: one
   buffer read from offset total_in, which the streaming round-trip harness does not meet: it hands inflate cbuf + off
   with total_in counted across deflate pieces). The model call is mkZCall inp aout (the stream's zstrm); at
   comprc := (total_in zeros) ++ inp it is Zr_infl_fl's (zi_inflateP_fl). NEW file, no frozen W5R text changes. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.Input Contracts.Stream.Private.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_infl_fl.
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
Local Notation psegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi.

(** ** the region call and W5's API over it *)
Definition zi_zcallP (inp : list Z) (x : istream) (aout : Z) : ZCall := mkZCall inp aout (iz_z x).

Definition zi_inflateP (fl : Z) (inp : list Z) (x : istream) (aout : Z) (ok : bool) : istream * Z * Z * list Z * Z :=
  let zc := zi_zcallP inp x aout in
  let '((s', zr), _) := inflate_p (wans ok) (iz_s x) zc fl in
  (mkIZ s' (zr_strm zr), ZIface.zlength (zc_input zc) - zr_consumed zr, aout - ZIface.zlength (zr_output zr), zr_output zr, zr_rc zr).

Definition zi_wantsP (fl : Z) (inp : list Z) (x : istream) (aout : Z) : bool :=
  snd (inflate_p (wans true) (iz_s x) (zi_zcallP inp x aout) fl).

Definition i_wantsP (fl : Z) (inp : list Z) (is : istream) (aout : Z) (w : option bptr) : bool :=
  zi_wantsP fl inp is aout && (match w with None => true | Some _ => false end).
Definition i_okP (fl : Z) (inp : list Z) (is : istream) (aout : Z) (w r : option bptr) : bool :=
  if i_wantsP fl inp is aout w then (match r with Some _ => true | None => false end) else true.
Definition i_windowP (fl : Z) (inp : list Z) (is : istream) (aout : Z) (w r : option bptr) : option bptr :=
  if i_wantsP fl inp is aout w then r else w.

(** the region call is Zr_infl_fl's at a padded buffer read from total_in *)
Definition pad_in (x : istream) (inp : list Z) : list Z := ZIface.zrepeat 0 (zs_total_in (iz_z x)) ++ inp.

Lemma skipn_repeat_app : forall {A} n (a : A) l, skipn n (repeat a n ++ l) = l.
Proof. intros A n. induction n as [|n IH]; intros a l; [reflexivity| cbn [repeat app skipn]; apply IH]. Qed.

Lemma zcallP_fl : forall inp x aout, 0 <= zs_total_in (iz_z x) ->
  zi_zcall (pad_in x inp) x (ZIface.zlength inp) aout = zi_zcallP inp x aout.
Proof.
  intros inp x aout H. unfold zi_zcall, zi_zcallP, pad_in, zfirstn, zskipn, ZIface.zrepeat, ZIface.zlength.
  rewrite skipn_repeat_app, Nat2Z.id, firstn_all. reflexivity.
Qed.

Lemma zi_inflateP_fl : forall fl inp x aout ok, 0 <= zs_total_in (iz_z x) ->
  zi_inflateP fl inp x aout ok = zi_inflate_fl fl (pad_in x inp) x (ZIface.zlength inp) aout ok.
Proof. intros fl inp x aout ok H. unfold zi_inflateP, zi_inflate_fl. rewrite (zcallP_fl inp x aout H). reflexivity. Qed.

Lemma zi_wantsP_fl : forall fl inp x aout, 0 <= zs_total_in (iz_z x) ->
  zi_wantsP fl inp x aout = zi_wantsG_fl fl (pad_in x inp) x (ZIface.zlength inp) aout.
Proof. intros fl inp x aout H. unfold zi_wantsP, zi_wantsG_fl. rewrite (zcallP_fl inp x aout H). reflexivity. Qed.

(** W5's step lemma over the region call (Zr_infl_fl.zi_stepG_fl's proof; IREL_step is generic in the call) *)
Lemma zi_stepP : forall fl s_a x inp aout gw ok,
  IREL s_a x -> ATY s_a -> ZC (zi_zcallP inp x aout) ->
  let zc := zi_zcallP inp x aout in
  let r_a := inflate_p (wans_g gw ok) s_a zc fl in
  let zr := snd (fst r_a) in
  exists s_c', zi_inflateP fl inp x aout ok = (mkIZ s_c' (zr_strm zr), ZIface.zlength (zc_input zc) - zr_consumed zr, aout - ZIface.zlength (zr_output zr), zr_output zr, zr_rc zr)
               /\ IREL (fst (fst r_a)) (mkIZ s_c' (zr_strm zr)) /\ ATY (fst (fst r_a))
               /\ zi_wantsP fl inp x aout = snd (inflate_p (wans_g gw true) s_a zc fl).
Proof.
  intros fl s_a x inp aout gw ok HI HA HZ. cbv zeta.
  pose proof (IREL_step s_a x (zi_zcallP inp x aout) gw ok fl HI HZ) as (E1 & _ & E3). cbv zeta in E1, E3.
  pose proof (IREL_step s_a x (zi_zcallP inp x aout) gw true fl HI HZ) as (_ & E2' & _). cbv zeta in E2'.
  unfold zi_inflateP, zi_wantsP.
  destruct (inflate_p (wans ok) (iz_s x) (zi_zcallP inp x aout) fl) as [[s_c' zr_c] ask_c] eqn:EC. cbn [fst snd] in E1, E3.
  exists s_c'. rewrite <- E1. split; [reflexivity|]. split; [rewrite E1; exact E3|]. split; [|symmetry; exact E2'].
  destruct HI as (_ & _ & INVa & _).
  pose proof (inflate_p_pure (wans_g gw ok) s_a (zi_zcallP inp x aout) fl (RefInflateSafeS2.INV_check _ INVa)) as PP.
  destruct (fst (inflate_p (wans_g gw ok) s_a (zi_zcallP inp x aout) fl)) as [sa' zra] eqn:EA. cbn [fst].
  exact (inflate_aty s_a _ _ _ sa' zra INVa HA PP).
Qed.

(** [RG] N4's window size after the region call (Zr_infl_fl.i_wszG_fl at the region call) *)
Definition i_wszP (fl : Z) (inp : list Z) (is : istream) (aout : Z) : Z :=
  i_wsz (fst (fst (fst (fst (zi_inflateP fl inp is aout true))))).

Lemma i_wszP_fl : forall fl inp x aout, 0 <= zs_total_in (iz_z x) ->
  i_wszP fl inp x aout = i_wszG_fl fl (pad_in x inp) x (ZIface.zlength inp) aout.
Proof. intros fl inp x aout H. unfold i_wszP, i_wszG_fl. rewrite (zi_inflateP_fl fl inp x aout true H). reflexivity. Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Section Api.
Variable R : zreps.

(** the region post, R form (Zr_infl_fl.inflate_postGR_fl with the room at Q and the input at P) *)
Definition inflate_postGR_P (fl : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S P Q : Z) (inp old : list Z) (is : istream) (aout : Z)
    (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) (lo B : Z) (canary : word) (m : mem)
    (r : option (zgptr * list Z)) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' p1' p2' ni',
    let rb := option_map (fun g => fst (fst g)) r in
    let Aw' := match r with Some g => snd (fst g) | None => Aw end in
    let '(is', ai', ao', bs, rc) := zi_inflateP fl inp is aout (i_okP fl inp is aout w rb) in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ lx_post_env m m' s s' (iblk_list (i_windowP fl inp is aout w rb) Aw' (i_wsz is') sp_ As) LB sp tp B lo canary
                   [(S, S + ZS_SIZEOF); (Q, Q + aout)] fc'
    /\ a0 = wint rc
    /\ Input.receive
              (fun i b t o c z => rw_cells psegs m' S (zs_pub i b t o c z p1' p2'))
              (Private.direct in_block (zr_i R) psegs (zr_i_frame R) S (iblk_list (i_windowP fl inp is aout w rb) Aw' (i_wsz is') sp_ As) is') m'
              P (ZIface.zlength inp) ni' ai' (i_total_in the_zapi is') Q (zlength bs) ao' (i_total_out the_zapi is')
              (fun xs => u8arr psegs m' Q (to_bytes xs)) zstore old bs.

(** the region post, G form (the window address an existential) *)
Definition inflate_postG_P (fl : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S P Q : Z) (inp old : list Z) (is : istream) (aout : Z)
    (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) (lo B : Z) (canary : word) (m : mem)
    (r : option bptr) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' p1' p2' Aw' ni',
    let '(is', ai', ao', bs, rc) := zi_inflateP fl inp is aout (i_okP fl inp is aout w r) in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ lx_post_env m m' s s' (iblk_list (i_windowP fl inp is aout w r) Aw' (i_wsz is') sp_ As) LB sp tp B lo canary
                   [(S, S + ZS_SIZEOF); (Q, Q + aout)] fc'
    /\ (w <> None -> Aw' = Aw)
    /\ a0 = wint rc
    /\ Input.receive
              (fun i b t o c z => rw_cells psegs m' S (zs_pub i b t o c z p1' p2'))
              (Private.direct in_block (zr_i R) psegs (zr_i_frame R) S (iblk_list (i_windowP fl inp is aout w r) Aw' (i_wsz is') sp_ As) is') m'
              P (ZIface.zlength inp) ni' ai' (i_total_in the_zapi is') Q (zlength bs) ao' (i_total_out the_zapi is')
              (fun xs => u8arr psegs m' Q (to_bytes xs)) zstore old bs.

Lemma postGR_P_of_postG_P_None : forall fl ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S P Q inp old is aout
                                        w Aw sp_ As lo B canary m s' ms',
  inflate_postG_P fl ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S P Q inp old is aout w Aw sp_ As lo B canary m None s' ms' ->
  inflate_postGR_P fl ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S P Q inp old is aout w Aw sp_ As lo B canary m None s' ms'.
Proof.
  intros until ms'. intros H. unfold inflate_postG_P in H. unfold inflate_postGR_P. cbn [option_map].
  destruct H as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc' & m' & p1' & p2' & Aw' & ni' & H).
  exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc', m', p1', p2', ni'.
  destruct (zi_inflateP fl inp is aout (i_okP fl inp is aout w None)) as [[[[is' ai'] ao'] bs] rc].
  destruct H as (EMS & ENV & HAW & EA0 & PUB & NI & ZR & UA).
  assert (EW : iblk_list (i_windowP fl inp is aout w None) Aw' (i_wsz is') sp_ As
               = iblk_list (i_windowP fl inp is aout w None) Aw (i_wsz is') sp_ As).   (* [RG] N4 *)
  { unfold i_windowP. destruct (i_wantsP fl inp is aout w); [reflexivity|].
    destruct w as [wp|]; [rewrite (HAW ltac:(discriminate)); reflexivity| reflexivity]. }
  rewrite EW in ENV, ZR.
  repeat (split; [assumption|]). assumption.
Qed.

(** inflate(strm, fl) on a stream, 0 <= fl <= 6, in region form: the input at P inside a known block, the room at Q
    inside a known block, apart *)
Definition inflate_stmtGR_P : Prop :=
  forall (fl : Z) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S P Q : Z) (inp old : list Z) (is : istream) (aout : Z)
         (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  0 <= fl <= 6 ->
  lx_env m s (iblk_list w Aw (i_wsz is) sp_ As) LB sp tp B lo errv canary ->   (* [RG] N4 *)
  rw_cells psegs m S (zs_pub P (zlength inp) (i_total_in the_zapi is) Q aout (i_total_out the_zapi is) p1 p2) ->
  zr_i R m S (iblk_list w Aw (i_wsz is) sp_ As) is ->
  (exists b, In b LB /\ blk_addr b <= P /\ P + zlength inp <= blk_addr b + blk_size b) ->
  u8ro psegs m P (av8 (arr_of_list inp) (arr_len (arr_of_list inp))) -> Forall (fun c => 0 <= c < 256) inp ->
  (exists b, In b LB /\ blk_addr b <= Q /\ Q + aout <= blk_addr b + blk_size b) ->
  u8arr psegs m Q (to_bytes old) -> zlength old = aout ->
  0 <= i_total_in the_zapi is -> i_total_in the_zapi is + zlength inp < 2^64 -> zlength inp < 2^31 -> 0 <= aout < 2^31 ->
  0 <= i_total_out the_zapi is -> i_total_out the_zapi is + aout < 2^63 ->
  (Q + aout <= P \/ P + zlength inp <= Q) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_INFLATE_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wz fl ->
  Monad.implM psegs (if i_wantsP fl inp is aout w then infl_allocN (i_wszP fl inp is aout) else Monad.mret None) s   (* [RG] N4 *)
        (inflate_postGR_P fl ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S P Q inp old is aout w Aw sp_ As lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATE) fc None m (seg_rom psegs)).
End Api.
End WithCeiling0.
