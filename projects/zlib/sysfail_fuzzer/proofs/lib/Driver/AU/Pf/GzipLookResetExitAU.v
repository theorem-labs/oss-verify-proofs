(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame PropExec MState Cells Mem Tac Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLookWalkPfAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Module Walk:=GzLookWalkPfAU.
Definition saved (pad:list byte) (s11:word) s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra:=Walk.glk_savedAU pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.
Definition site (sniff:bool):=if sniff then 1068 else 324.
Definition flag (sniff:bool) junk:= if sniff then 0 else if junk=? -1 then 0 else 1.
Definition writes p:=[(p+72,p+76);(p+68,p+72);(p+64,p+68)].
Theorem call_frame (sniff:bool) p h top lo R m v4 v7 v8 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  t3 t4 t5 t6 fr fc pad current9 current10 current11 :
  let sh:=wz (shadow_of p+8) in let link:=wz (AddrAUS.f_gz_look+site sniff) in
  (112=96 -> current11=s11) -> (if sniff then v8 else v7)=sh -> Walk.glk_st_preAU p m R top lo (saved pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells image m (p+72) [C4 (wz (gz_how h))] -> rw_cells image m (p+68) [C4 (wz (gz_junk h))] ->
  rw_cells image m (p+64) [C4 (wz (gz_direct h))] -> gz_s32 (gz_junk h) ->
  evtF image R (fun last=>exists mf,
     last=MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz 0) (wz 2) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (ret_pc ra) fc None mf (seg_rom image) /\
     rw_cells image mf (p+72) [C4 (wz GZIP)] /\ rw_cells image mf (p+68) [C4 (wz (flag sniff (gz_junk h)))] /\
     rw_cells image mf (p+64) [C4 (wz 0)] /\ munch (writes p) m mf /\ wmono image m mf /\ mem_inv image mf /\ stk image mf lo top)
    (Walk.glk_msAU (AddrAUS.f_gz_look+site sniff) p (wz (p+64)) (wz (p+68)) v4 sh v7 v8 current9 current10 current11
      link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros sh link kept11 registered frame how junk direct range. pose proof frame as (_ & (_ & _ & _ & geo & fp) & _).
  assert (choice:(gz_junk h= -1 /\ flag false (gz_junk h)=0) \/ (gz_junk h<> -1 /\ flag false (gz_junk h)=1)).
  { unfold flag;destruct (Z.eqb_spec (gz_junk h) (-1));auto. }
  destruct sniff;cbn in registered;subst.
  all:eapply evtF_cut.
  1:eapply Walk.gz_look_reset2_ret_walkAU;first [exact frame|exact how|exact junk|exact direct|exact (wz 0)].
  2:eapply Walk.gz_look_reset_ret_walkAU;first [exact frame|exact how|exact junk|exact direct|exact range|exact choice|exact (wz 0)].
  all:intros at_exit (mf & -> & storedhow & storedjunk & storeddirect & changes & kept & valid & stack & mono).
  all:eapply evtF_mono;[eapply Walk.gz_look_exit_walkAU;exact (conj kept (conj stack (conj valid (conj geo fp))))|].
  all:intros last (-> & restored);exists mf;split;[try rewrite (kept11 eq_refl);reflexivity|exact (conj storedhow (conj storedjunk (conj storeddirect (conj changes (conj mono (conj valid restored))))))].
Qed.

Definition call_saved sniff p h top lo R m v4 v7 v8 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  t3 t4 t5 t6 fr fc pad current9 :=
  call_frame sniff p h top lo R m v4 v7 v8 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc pad current9 s10 s11 (fun _=>eq_refl).

Definition call sniff p h top lo R m v4 v7 v8 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  t3 t4 t5 t6 fr fc pad :=
  call_saved sniff p h top lo R m v4 v7 v8 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc pad s9.
