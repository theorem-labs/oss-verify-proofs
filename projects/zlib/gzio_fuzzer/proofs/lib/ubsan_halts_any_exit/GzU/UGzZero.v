(* SPDX-License-Identifier: MIT *)
(** * GzU.UGzZero — on the UBSan image ([usegs]), from projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzP/GzZero.v — gz_zero's contract (gzwrite.c)

    gz_zero at 0x1dfc0 (gz_init first when nothing is allocated yet): the pending input compressed (gz_comp), then
    [len] zeros, at most [size] at a time.  The first round memsets the start of [in] (musl's memset); every round
    points [next_in] at [in], sets [avail_in], moves [x.pos] and calls gz_comp(Z_NO_FLUSH).  The binary peels the
    first round, as the model's [first] flag does.  The callees by their statements at [gzio_pc_u] /
    [gzio_callee_pc_u]: [GzContracts.gz_init_stmt] (proved: UGzInit) / [gz_comp_stmt2] and 
    [UCallees.memset_cspec]; the caller's world by [GzEnvLaws.env_laws].  The UBSan code differs from the plain
    build's in:
    - its 48-byte frame saves ra and s0..s3 above 8 bytes it does not write; s4 is not used;
    - the result is in a1 at the epilogue (0x1e104), and the zeros left are in s1 in the first round, then in s2
      with 0xffffffff in s1 in the loop (the plain build: s1, with s3 the mask);
    - UBSan's checks: the state's alignment after the entry ([UTrap.handle_align]), and in each round x.pos + n
      and the zeros left - n (signed), closed by [UTrap.utrap_close]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzCallees
     GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall GzInit GzComp GzZFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzI Require GiKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap UCallees UGzComp.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** UBSan's checks: the trap on the branch's taken side. *)
Local Ltac br_trap := let K := fresh "K" in if_cases K; GiKit.br_norm K; [utrap_close K | clear K].

(** GzP/GzInit's [ileave] at [usegs]. *)
Local Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
  lazymatch goal with
  | |- ITree.impl _ _ (?c ?s) (ITree.epost (fun p => ?Q (fst p) (snd p))) ?ms => change (implM usegs c s Q ms)
  | _ => idtac
  end.

Section Zero.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = munr.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable wr_ok : St -> Z -> Prop.

Hypothesis Hlaws : env_laws usegs addr env frame client.
Hypothesis Hinit : gz_init_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Hypothesis Hcomp : gz_comp_stmt2 usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                     iblocks env frame wr_ok.
(* memset at the UBSan image: GzU/UCallees text of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzP/GzZero's memset_cspec *)
Hypothesis Hmemset : memset_cspec cstack_of addr env frame.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_nn : forall f, 0 <= stack_of f.
Hypothesis Hstk_init : 48 + stack_of FGz_init <= stack_of FGz_zero.
Hypothesis Hstk_comp : 48 + stack_of FGz_comp <= stack_of FGz_zero.
Hypothesis Hstk_memset : 48 + cstack_of CMemset <= stack_of FGz_zero.
Hypothesis Hzrd_keep : zrd_keep_law usegs addr zrd dblocks.
Hypothesis Hzri_keep : zri_keep_law usegs addr zri iblocks.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.

(* [hide_impls] wraps every Prop implication hypothesis
   [H : A -> B] as [H : hid (A -> B)]. lia reads an implication hypothesis as a disjunction and splits on it, also
   inside zstep (zsimp's range rewrite and the store side conditions). After a call these walks carry twenty-odd of
   them, and one lia then took 400 s. A hidden implication still applies, since [hid] unfolds by delta, so only lia
   and zify stop seeing it. The statements are unchanged. *)
Local Definition hid (P : Prop) : Prop := P.
Local Ltac hide_impls :=
  repeat match goal with
  | H : ?A -> ?B |- _ =>
      let T := type of H in
      lazymatch type of T with Prop => change (hid (A -> B)) in H end
  end.

(** What gz_zero keeps of its entry handle [g] in the current one [gh]: the direct flag, the position not
    lowered and the position plus the pending skip, no caller buffer pending and room after the input, the size
    once set. *)
Definition zk (g gh : G) : Prop :=
  g_direct gh = g_direct g /\ x_pos (g_x g) <= x_pos (g_x gh)
  /\ x_pos (g_x gh) + g_skip gh = x_pos (g_x g) + g_skip g
  /\ src_ok gh /\ room_ok gh /\ (g_size g <> 0 -> g_size gh = g_size g)
  (* w_back's two appended clauses *)
  /\ (src_in g -> src_in gh) /\ (size_want g -> size_want gh).

(** gz_zero's frame (entry [sp]; ra and s0..s3 saved, the 8 bytes below them [j] as the entry left them) and the
    handle [gh] in state [st] and memory [mm]: what holds at every point of its body between calls. *)
Definition zinv (ra sp tp s0 s1 s2 s3 : word) (j : list byte) (c : Cl) (s : St) (m : mem) (lo file : Z) (g : G)
    (gh : G) (st : St) (mm : mem) : Prop :=
  zk g gh
  /\ env c st mm (owned dblocks iblocks (Some gh)) (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo
  /\ frame c s st m mm sp []
  /\ rw_cells usegs mm (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
  /\ file = addr (g_self gh) /\ g_fd gh = g_fd g /\ g_mode gh = GZ_WRITE
  /\ gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mm file gh /\ gz_ok gh
  /\ fresh_ok gh /\ msg_ok gh /\ out_ok gh.

(** A round's handle: [k] bytes pending in [in] from its start. *)
Lemma zr_ok_round : forall (g : G) k, gz_ok g -> 0 <= k < 2 ^ 32 -> gz_ok (set_src (SrcIn 0) (set_ain k g)).
Proof using. intros g k H Hk. unfold gz_ok in *. destruct g; cbn in *. unfold in_int in *. intuition lia. Qed.

(** [in]'s bytes replaced, as many. *)
Lemma zr_ok_inb : forall (g : G) l, gz_ok g -> zlen l = zlen (b_data (g_in g)) -> gz_ok (set_inb l g).
Proof using. intros g l H Hl. unfold gz_ok in *. destruct g; cbn in *. unfold in_int in *. rewrite Hl. intuition lia. Qed.

(** After a round: [x.pos] and [skip] moved, the ghost seek with them. *)
Lemma zr_ok_skip : forall (g : G) p v, gz_ok g -> - POS_MAX <= p <= POS_MAX -> 0 <= v < 2 ^ 63 ->
  gz_ok (set_skip14 v (set_pos p g)).
Proof using. intros g p v H Hp Hv. unfold gz_ok, set_skip14 in *. destruct g; cbn in *. unfold in_int in *. intuition lia. Qed.

(** With gz_ok's seek law, the position used is [x.pos + skip]. *)
Lemma gz_used_ok : forall (g : G), gz_ok g -> gz_used g = x_pos (g_x g) + g_skip g.
Proof using.
  intros g H. unfold gz_used. rewrite (gz_ok_seek g H).
  destruct (Z.eqb_spec (g_skip g) 0) as [E|E]; cbn; lia.
Qed.

Lemma zlen_zrep : forall k v, 0 <= k -> zlen (zrep k v) = k.
Proof using. intros k v Hk. unfold zlen, zrep. rewrite repeat_length. lia. Qed.

(** The first round's [in]: [k] zeros, then the rest as it was. *)
Lemma lput_zeros : forall (l : list Z) k, 0 <= k ->
  lput l 0 (zrep k 0) = zrep k 0 ++ skipn (Z.to_nat k) l.
Proof using. intros l k Hk. unfold lput, zrep. cbn [Z.to_nat firstn app]. rewrite repeat_length. reflexivity. Qed.

Theorem gz_zero_ok :
  gz_zero_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok.
Proof using Hwr_frame Hzri_keep Hzrd_keep Hstk_memset Hstk_comp Hstk_init Hstk_nn Hcstk Hmemset Hcomp Hinit Hlaws client Halign cstack_of gunr_munr gbind_mbind gret_mret.
  unfold gz_zero_stmt, gz_contract, call_contract.
  intros g file Hskp Hmode Hpm Hfresh Hmsgok Houtok Hsrc Hrm.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv ([Hf Ha0] & Hwr) Hlo Hsp Hfc.
  subst a0. unfold gzio_pc_u.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst0. pose proof Hst0 as (Hlo0 & _ & _).
  pose proof (Hstk_nn FGz_init) as Hsi. pose proof (Hstk_nn FGz_comp) as Hsc. pose proof (Hcstk CMemset) as Hsm.
  assert (Hspm : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) <= bv_unsigned sp)
    by (rewrite sp_minus by lia; lia).
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile _] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi.
  (* the frame, carved here so that its unwritten 8 bytes [j0] can name the invariant *)
  carve_frame 48%nat Hst0.
  lazymatch goal with FR : rw_cells _ _ _ [CB 48 ?jk] |- _ =>
    apply (rw_cells_split_CB usegs _ _ [] 48 jk [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity];
    cbn [mk_CB_cells app] in FR
  end.
  lazymatch goal with FR : rw_cells _ _ _ (CB 8 ?jk :: _) |- _ => set (j0 := jk) in FR end.
  pose (ZI := zinv ra sp tp s0 s1 s2 s3 j0 c s m lo file g).
  pose (Q := gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
               (fun r0 : G * Z => owned dblocks iblocks (Some (fst r0)))
               (fun r0 s0' m0' a0' => res_w usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks file
                                        r0 s0' m0' a0'
                                      /\ w_back g (fst r0) /\ gz_used (fst r0) <= x_pos (g_x g) + g_skip g
                                      /\ (snd r0 = 0 \/ snd r0 = -1) /\ g_direct (fst r0) = g_direct g
                                      /\ x_pos (g_x g) <= x_pos (g_x (fst r0))
                                      /\ (snd r0 = 0 -> x_pos (g_x (fst r0)) = x_pos (g_x g) + g_skip g
                                                        /\ g_skip (fst r0) = 0)
                                      /\ (g_size g <> 0 -> g_size (fst r0) = g_size g)
                                      /\ (snd r0 = 0 -> s_ain (g_strm (fst r0)) = 0)
                                      /\ (g_size g <> 0 -> snd r0 = 0)
                                      /\ s_ain (g_strm (fst r0)) = 0)).
  (* the epilogue at 0x17edc: a0 = s1, ra and s0..s3 back, the frame popped *)
  hide_impls.
  assert (EPI : forall gh st mm r (ra' t0' t1' t2' s0' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3'
                                      t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     ZI gh st mm -> frm0 fc' -> (r = 0 \/ r = -1) -> (r = 0 -> g_skip gh = 0) ->
     s_ain (g_strm gh) = 0 -> (g_size g <> 0 -> r = 0) ->
     evt usegs (Q (gh, r) st)
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' s0' (Z_to_bv 64 r) a0' a1' a2' a3' a4'
                a5' a6' a7' s2' s3' s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 124752) fc' None mm (seg_rom usegs))).
  { intros gh st mm r ra' t0' t1' t2' s0' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3' t3' t4' t5' t6'
           F' fc' Hzi Hfc' Hr Hr0 Hra Hrz.
    destruct Hzi as (Hzk & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk').
    hide_impls.
    do 8 zstep.
    apply evt_done. unfold Q, gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc'|].
    split.
    { cbn [fst]. eapply (Lpop c st mm _ sp (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo s m _ Henv' Henv Hspm).
      rewrite sp_minus by lia. pose proof (stk_of_rw_cells usegs _ _ _ FR') as Hs'. cbn in Hs'.
      change (Z.of_nat 48) with 48 in Hs'.
      replace (bv_unsigned sp + -48 + 48) with (bv_unsigned sp) in Hs' by lia. exact Hs'. }
    split; [exact Hfr'|].
    split; [apply keeps_nil|].
    destruct Hzk as (Edir & Ep & Eps & Hsr & Hrr & Esk & Hsin & Hswt).
    pose proof (gz_used_ok gh Hok') as Eu.
    cbn [fst snd].
    split.
    { unfold res_w, res_int. cbn [fst snd].
      split; [split; [rewrite gzw_wz; reflexivity|]| split; [exact Hfresh'| split; [exact Hmsg'| exact Houtk']]].
      split.
      - split; [exact Efile| exact Hrel'].
      - intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hok'| split; [lia| unfold GZ_STATE_SIZE; lia]]. }
    split; [unfold w_back; split; [rewrite Emode', Hmode; reflexivity| split; [exact Efd| split; [intros _ _; split; assumption| split; [exact Hsin| exact Hswt]]]]|].
    split; [lia|]. split; [exact Hr|]. split; [exact Edir|]. split; [exact Ep|].
    split; [intros E; specialize (Hr0 E); lia|]. split; [exact Esk|]. split; [intros _; exact Hra|].
    split; [exact Hrz| exact Hra]. }
  (* a gz_comp(state, Z_NO_FLUSH) call from the body, back at [rpc] with the handle carried *)
  hide_impls.
  assert (CALLC : forall gh st mm (rpc : Z) (K : G * Z -> M St (G * Z))
                         (t0' t1' t2' s1' a2' a3' a4' a5' a6' a7' s2' s3' t3' t4' t5' t6' : word)
                         (F' : bvmap 5 word) (fc' : bv 32),
     ZI gh st mm -> frm0 fc' -> s_ain (g_strm gh) < 2 ^ 31 ->
     (forall g3 r st1 m1 (t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' : word)
             (F'' : bvmap 5 word) (fc'' : bv 32),
        ZI g3 st1 m1 -> frm0 fc'' -> (r = 0 \/ r = -1) -> s_ain (g_strm g3) = 0 ->
        (g_size gh <> 0 -> g_size g3 = g_size gh) -> (g_size gh <> 0 -> r = 0) ->
        x_pos (g_x g3) = x_pos (g_x gh) -> g_skip g3 = g_skip gh ->
        implM usegs (K (g3, r)) st1 Q
          (MS (mkR (Z_to_bv 64 rpc) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0'' t1'' t2'' (Z_to_bv 64 file) s1'
                   (gzw r) a1'' a2'' a3'' a4'' a5'' a6'' a7'' s2' s3' s4 s5 s6 s7 s8 s9 s10 s11 t3'' t4'' t5'' t6'')
              F'' (ret_pc (Z_to_bv 64 rpc)) fc'' None m1 (seg_rom usegs))) ->
     implM usegs (mbind (gz_comp gops gfuel gh Z_NO_FLUSH) K) st Q
       (MS (mkR (Z_to_bv 64 rpc) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' (Z_to_bv 64 file) s1'
                (Z_to_bv 64 file) (Z_to_bv 64 0) a2' a3' a4' a5' a6' a7' s2' s3' s4 s5 s6 s7 s8 s9 s10 s11
                t3' t4' t5' t6')
           F' (Z_to_bv 64 126472) fc' None mm (seg_rom usegs))).
  { intros gh st mm rpc K t0' t1' t2' s1' a2' a3' a4' a5' a6' a7' s2' s3' t3' t4' t5' t6' F' fc'
           Hzi Hfc' Hain Hcont.
    pose proof Hzi as (Hzk & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk').
    pose proof Hzk as (Edir & Ep & Eps & Hsr & Hrr & Esk & Hsin & Hswt).
    eapply implM_bind.
    { pose proof (Hcomp gh file 0) as HC. unfold gz_contract, call_contract in HC. cbn [gzio_pc_u] in HC.
      eapply HC.
      - unfold Z_BLOCK. lia.
      - exact Emode'.
      - exact Hfresh'.
      - exact Hmsg'.
      - exact Houtk'.
      - exact Hain.
      - exact Henv'.
      - split.
        { split; [split; [split; [exact Efile| exact Hrel']|]| reflexivity].
          intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hok'| split; [lia| unfold GZ_STATE_SIZE; lia]]. }
        split; [rewrite gzw_wz; reflexivity|].
        split; [rewrite Efd; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr' Hwr)|].
        intros bs off ua Esrc Ha. destruct (Hsr Ha) as [o Eo]. rewrite Eo in Esrc. discriminate Esrc.
      - rewrite sp_minus by lia. lia.
      - rewrite sp_minus by lia. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc'. }
    intros [g3 r] st1 ms1 Hpost1.
    destruct Hpost1 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                        F1 & fc1 & m1 & Ems & Hfc1 & Henv1 & Hfr1 & Hkp1 & HR1).
    subst ms1. cbn [fst snd] in Henv1, HR1.
    destruct HR1 as ([[Ea0 Hgzf1] [Hfresh1 [Hmsg1 Houtk1]]] & Hwb & Eu1 & Hr & Esz & Ep1 & Hain1 & Edir1 & Hnf1
                     & Hain3).
    subst e0.
    pose proof Hgzf1 as [[Hfile1 Hrel1] Hok1]. destruct (Hok1 g3 eq_refl) as [Hgok1 _].
    destruct Hwb as (Emd3 & Efd3 & Hsr3 & Hsi3 & Hsw3).
    assert (Esk3 : g_skip g3 = g_skip gh).
    { pose proof (gz_used_ok g3 Hgok1) as U3. pose proof (gz_used_ok gh Hok') as Uh. lia. }
    apply Hcont; [| exact Hfc1| exact Hr| exact Hain3| exact Esz| exact Hnf1| exact Ep1| exact Esk3].
    split.
    { split; [rewrite Edir1; exact Edir|]. split; [rewrite Ep1; exact Ep|]. split; [rewrite Ep1, Esk3; exact Eps|].
      destruct (Hsr3 Hsr Hrr) as [Hsr3a Hrr3a]. split; [exact Hsr3a|]. split; [exact Hrr3a|].
      split; [intros Hs0; rewrite <- (Esk Hs0); apply Esz; rewrite (Esk Hs0); exact Hs0|]. split; [intros Hi; exact (Hsi3 (Hsin Hi))| intros Hw; exact (Hsw3 (Hswt Hw))]. }
    split; [exact Henv1|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H)))|].
    split.
    { apply (rw_cells_agree usegs mm m1 _ _ FR'). intros x Hx. cbn in Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
    split; [exact Hfile1|]. split; [rewrite Efd3; exact Efd|]. split; [rewrite Emd3; exact Emode'|].
    split; [exact Hrel1|]. split; [exact Hgok1|]. split; [exact Hfresh1|]. split; [exact Hmsg1| exact Houtk1]. }
  (* the state block lies outside gz_zero's frame *)
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hss_all. cbn [owned gz_allocs] in Hss_all.
  pose proof Hss_all as Hssep. cbn [fp_of map] in Hssep.
  apply Forall_inv in Hssep. cbn [fst snd] in Hssep. rewrite <- Hfile in Hssep. unfold GZ_STATE_SIZE in Hssep.
  (* the loop at 0x17e74: s1 = -1, s2 = skip, s3 = -1 *)
  assert (LOOP : forall n gh st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
                        (F' : bvmap 5 word) (fc' : bv 32),
     ZI gh st mm -> frm0 fc' -> g_size gh <> 0 -> 0 < g_skip gh ->
     implM usegs (gz_zero_loop gops gfuel n gh false) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' (Z_to_bv 64 file) (Z_to_bv 64 (-1))
                a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (g_skip gh)) (Z_to_bv 64 (-1)) s4 s5 s6 s7 s8 s9 s10 s11
                t3' t4' t5' t6')
           F' (Z_to_bv 64 124624) fc' None mm (seg_rom usegs))).
  { induction n as [|n IH]; intros gh st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
           F' fc' Hzi Hfc' Hsz Hsk.
    { cbn [gz_zero_loop]. rewrite gunr_munr. apply implM_unr. }
    pose proof Hzi as (Hzk & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk').
    pose proof Hzk as (Edir & Ep & Eps & Hsr & Hrr & Esk & Hsin & Hswt).
    pose proof Hok' as Hok''. gz_ok_parts Hok''.
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    cbn [gz_zero_loop].
    set (k := if g_size gh >? g_skip gh then g_skip gh else g_size gh).
    assert (Hk : 0 < k <= g_skip gh /\ k <= g_size gh).
    { unfold k. destruct (Z.gtb_spec (g_size gh) (g_skip gh)); lia. }
    unfold implM. apply impl_from_evt.
    hide_impls.
    zstep. rewrite zx32_wz by lia.
    match goal with |- evt _ ?P _ => set (PR := P) end.
    (* both arms of [n = min(skip, size)] meet at 0x17e80 with n in s2 *)
    assert (RND : forall s2v, s2v = Z_to_bv 64 k ->
                  evt usegs PR
                    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' (Z_to_bv 64 file)
                             (Z_to_bv 64 (-1)) (Z_to_bv 64 (g_size gh)) a1' a2' a3' a4' a5' a6' a7' s2v
                             (Z_to_bv 64 (-1)) s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F' (Z_to_bv 64 124636) fc' None mm (seg_rom usegs))).
    { intros s2v Es2v. subst s2v PR.
      pose proof Hfields as Hfields0.
      destruct Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
      destruct (F1 Hsz) as (pin & Epin & Einp).
      assert (Hdl : zlen (b_data (g_in gh)) = 2 * g_size gh) by (rewrite (Hinlen Hsz), Emode'; reflexivity).
      assert (Hsep_in : file + 248 <= inp \/ inp + 2 * g_size gh <= file).
      { pose proof Hdisj as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ gh pin Hsz Epin) in D.
        cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
        rewrite <- Efile, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
      pose proof Hmem as Hm. destruct Hm as (Hin & _). specialize (Hin Hsz).
      pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi.
      pose proof (keep_intro _ Hin) as KHin. clear Hin.
      pose proof (munch_refl [(file, file + 184)] mm) as MUs. pose proof (wmono_refl usegs mm) as WMs.
      hide_impls.
      zstep. zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m2 end.
      (* the handle is [g2] now: next_in = in, avail_in = k *)
      set (g2 := set_src (SrcIn 0) (set_ain k gh)).
      unfold keep in KHin.
      assert (Hin2 : u8arr usegs m2 inp (gz_bytes (b_data (g_in gh)))).
      { eapply u8arr_transport; [exact KHin| exact MUs| exact WMs|]. unfold gz_bytes. rewrite length_map. cbn.
        split; [| exact I]. unfold zlen in Hdl. lia. }
      assert (Hrel2 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 file g2).
      { rewrite Efile.
        eapply (gz_rel_zin usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
                 mm m2 gh g2 nxt inp outp start skip ni inp no ti to how eof past rst ao pad0 pad1 p1 p2
                 nxt start skip no how eof past rst ao).
        - exact Hsz.
        - exact Hfields0.
        - exact Hmem.
        - rewrite <- Efile. exact Hz.
        - exact Hdisj.
        - exact Hrng.
        - eapply zf_hzin_keeps; [exact Hsz| exact Epin| exact Hdisj| | exact WMs].
          eapply munch_weaken; [| exact MUs]. intros x Hx. cbn in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx.
          rewrite <- Efile in Hx. split; [lia| exact I].
        - rewrite <- Efile. exact Hhead.
        - rewrite <- Efile. exact Hzs.
        - refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj _ (conj F8 _)))))))).
          + intros _. cbn. lia.
          + (* next_in = in, the round's zeros from its start *)
            intros _. split; [intros _; cbn; left; split; lia| intros Hs0; exfalso; exact (Hsz Hs0)].
        - exact Hin2.
        - intros _. exists 0. split; [reflexivity|]. split; [lia|]. cbn. rewrite Hdl. lia.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      assert (Hin_b : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some gh))))
        by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
      destruct (Lown c st mm m2 _ (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo Henv') as [Henv2 Hf2].
      { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
        pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
      { exact WMs. }
      { exact Hmi. }
      assert (Hzi2 : ZI g2 st m2).
      { split.
        { split; [exact Edir|]. split; [exact Ep|]. split; [exact Eps|].
          split; [intros _; exists 0; reflexivity|].
          split; [intros _ _; cbn; unfold in_off; cbn; lia|]. split; [exact Esk|].
          split; [intros _; exists 0; reflexivity| exact Hswt]. }
        split; [exact Henv2|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Lmono _ _ _ _ _ _ _ [] [] Hf2 Hspm (fun x H => H)))|].
        split; [exact FR'|].
        split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
        split; [exact Hrel2|].
        split; [apply zr_ok_round; [exact Hok'| lia]|].
        split; [split; [intros E; exfalso; exact (Hsz E)| exact (proj2 Hfresh')]|].
        split; [exact Hmsg'| exact Houtk']. }
      hide_impls.
      zstep. zstep. zstep. ileave. rewrite gbind_mbind.
      hide_impls.
      eapply (CALLC g2 st m2 124660); [exact Hzi2| exact Hfc'| cbn; lia|].
      intros g3 r st1 m1 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' F'' fc''
             Hzi3 Hfc3 Hr Hain3 Esz3 Hnf3 Ep3 Esk3.
      replace (ret_pc (Z_to_bv 64 124660)) with (Z_to_bv 64 124660) by (apply bv_eq; vm_compute; reflexivity).
      cbv beta iota zeta.
      destruct Hr as [-> | ->]; [| exfalso; specialize (Hnf3 Hsz); discriminate Hnf3].
      change (0 =? -1) with false. cbv iota.
      rewrite Hain3, Z.sub_0_r.
      (* the round's zeros counted at 0x17e98: x.pos + k, skip - k *)
      clear Hhead Hzs Hfields0 F1 F2 F3 F4 F5 F6 F7 F8 Hmem Hz Hdisj Hrng KHin MUs WMs Hin2 Hrel2 Henv2 Hf2 Hzi2.
      assert (Hsz3 : g_size g3 <> 0) by (rewrite (Esz3 Hsz); exact Hsz).
      assert (Hsk3 : k <= g_skip g3) by (rewrite Esk3; cbn; lia).
      pose proof Hzi3 as (Hzk3 & Henv3 & Hfr3 & FR3 & Efile3 & Efd3 & Emode3 & Hrel3 & Hok3 & Hfresh3 & Hmsg3
                          & Houtk3).
      pose proof Hzk3 as (Edir3 & Ep3' & Eps3 & Hsr3 & Hrr3 & Esk3' & Hsin3 & Hswt3).
      pose proof Hok3 as Hok3'. gz_ok_parts Hok3'.
      destruct Hrel3 as (nxt3 & inp3 & outp3 & start3 & skip3 & ni3 & no3 & ti3 & to3 & how3 & eof3 & past3 & rst3
                         & ao3 & pad03 & pad13 & p13 & p23 & Hhead3 & Hzs3 & Hfields3 & Hmem3 & Hz3 & Hdisj3 & Hrng3).
      unfold gz_head in Hhead3. unfold GZ_OFF_STRM, zs_head in Hzs3. rewrite Hain3 in Hzs3.
      pose proof Hfields3 as Hfields30. destruct Hfields3 as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
      rewrite G6 in Hhead3.
      destruct (G1 Hsz3) as (pin3 & Epin3 & Einp3).
      assert (Hdl3 : zlen (b_data (g_in g3)) = 2 * g_size g3) by (rewrite (Hinlen0 Hsz3), Emode3; reflexivity).
      assert (Hsep_in3 : file + 248 <= inp3 \/ inp3 + 2 * g_size g3 <= file).
      { pose proof Hdisj3 as D. unfold gz_fp, gz_allocs, fp_of in D.
        rewrite (zf_owned_split _ _ g3 pin3 Hsz3 Epin3) in D.
        cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
        rewrite <- Efile3, <- Einp3 in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl3 in D1. lia. }
      pose proof Hmem3 as Hm3. destruct Hm3 as (Hin3 & _). specialize (Hin3 Hsz3).
      pose proof (Lmi _ _ _ _ _ _ _ Henv3) as Hmi3.
      pose proof (keep_intro _ Hin3) as KHin3. clear Hin3.
      pose proof (munch_refl [(file, file + 184)] m1) as MUs3. pose proof (wmono_refl usegs m1) as WMs3.
      unfold implM. apply impl_from_evt.
      assert (Hpk3 : - POS_MAX <= x_pos (g_x g3) + k <= POS_MAX) by lia.
      assert (Hpk30 : - POS_MAX <= x_pos (g_x g3) <= POS_MAX) by lia.
      unfold POS_MAX in Hpk3, Hpk30.
      hide_impls.
      do 9 zstep. br_trap. do 6 zstep. br_trap. do 1 zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m4 end.
      match type of Hhead3 with context [bv_swrap 32 (k - ?u)] =>
        replace u with 0 in * by (vm_compute; reflexivity) end.
      assert (Ek : bv_swrap 32 (k - 0) mod 18446744073709551616 mod 4294967296 = k).
      { rewrite Z.sub_0_r, SysStep.swrap32_small by lia. rewrite !Z.mod_small by lia. reflexivity. }
      rewrite Ek in Hhead3. rewrite Ek.
      set (g4 := set_skip14 (g_skip g3 - k) (set_pos (x_pos (g_x g3) + k) g3)).
      unfold keep in KHin3.
      assert (Hin4 : u8arr usegs m4 inp3 (gz_bytes (b_data (g_in g3)))).
      { eapply u8arr_transport; [exact KHin3| exact MUs3| exact WMs3|]. unfold gz_bytes. rewrite length_map. cbn.
        split; [| exact I]. unfold zlen in Hdl3. lia. }
      assert (Hrel4 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m4 file g4).
      { rewrite Efile3.
        eapply (gz_rel_zin usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
                 m1 m4 g3 g4 nxt3 inp3 outp3 start3 (g_skip g3 - k) ni3 ni3 no3 ti3 to3 how3 eof3 past3 rst3 ao3
                 pad03 pad13 p13 p23 nxt3 start3 skip3 no3 how3 eof3 past3 rst3 ao3).
        - exact Hsz3.
        - exact Hfields30.
        - exact Hmem3.
        - rewrite <- Efile3. exact Hz3.
        - exact Hdisj3.
        - exact Hrng3.
        - eapply zf_hzin_keeps; [exact Hsz3| exact Epin3| exact Hdisj3| | exact WMs3].
          eapply munch_weaken; [| exact MUs3]. intros x Hx. cbn in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx.
          rewrite <- Efile3 in Hx. split; [lia| exact I].
        - rewrite <- Efile3. exact Hhead3.
        - rewrite <- Efile3. replace (s_ain (g_strm g4)) with 0 by (cbn; first [exact Hain3| symmetry; exact Hain3]). exact Hzs3.
        - refine (conj G1 (conj G2 (conj G3 (conj G4 (conj G5 (conj _ (conj G7 G8))))))). reflexivity.
        - exact Hin4.
        - intros Ha. exfalso. cbn in Ha. lia.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      assert (Hin_b3 : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some g3))))
        by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile3; reflexivity).
      destruct (Lown c st1 m1 m4 _ (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo Henv3) as [Henv4 Hf4].
      { eapply munch_weaken; [| exact MUs3]. intros x [_ Hx]. split; [| exact I].
        pose proof (outside_mem _ _ _ x Hin_b3 Hx). lia. }
      { exact WMs3. }
      { exact Hmi3. }
      assert (Hzi4 : ZI g4 st1 m4).
      { split.
        { split; [exact Edir3|]. split; [cbn; lia|]. split; [cbn; lia|].
          split; [intros Ha; cbn in Ha; lia|]. split; [intros _ Ha; cbn in Ha; lia|]. split; [exact Esk3'|].
          split; [exact Hsin3| exact Hswt3]. }
        split; [exact Henv4|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr3 (Lmono _ _ _ _ _ _ _ [] [] Hf4 Hspm (fun x H => H)))|].
        split; [exact FR3|].
        split; [exact Efile3|]. split; [exact Efd3|]. split; [exact Emode3|].
        split; [exact Hrel4|].
        split; [apply zr_ok_skip; [exact Hok3| unfold POS_MAX in *; lia| lia]|].
        split; [split; [intros E; exfalso; exact (Hsz3 E)| exact (proj2 Hfresh3)]|].
        split; [exact Hmsg3| exact Houtk3]. }
      hide_impls.
      zstep. first [if_lit | idtac].
      hide_impls.
      zstep. brf Kd.
      - (* more zeros left: the next round *)
        ileave.
        rewrite (proj2 (Z.eqb_neq (g_skip g4) 0) ltac:(cbn; lia)). cbv iota.
        hide_impls.
        eapply IH; [exact Hzi4| exact Hfc3| cbn; exact Hsz3| cbn; lia].
      - (* all [skip] zeros in: 0 *)
        ileave.
        rewrite (proj2 (Z.eqb_eq (g_skip g4) 0) ltac:(cbn; lia)). cbv iota. rewrite gret_mret. apply implM_ret.
        hide_impls.
        zstep. zstep.
        hide_impls.
        apply (EPI g4 st1 m4 0); [exact Hzi4| exact Hfc3| left; reflexivity| intros _; cbn; lia
                                  | cbn; exact Hain3| intros _; reflexivity]. }
    hide_impls.
    zstep. brf Kb.
    - apply RND. unfold k. rewrite !signed64_small in Kb by lia.
      destruct (Z.gtb_spec (g_size gh) (g_skip gh)); [reflexivity| lia].
    - zstep. apply RND. unfold k. rewrite !signed64_small in Kb by lia.
      destruct (Z.gtb_spec (g_size gh) (g_skip gh)); [lia| reflexivity]. }
  (* the first round at 0x17e00: memset the start of [in], then on as the loop *)
  assert (FIRST : forall n gh st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s1' t3' t4' t5' t6' : word)
                         (F' : bvmap 5 word) (fc' : bv 32),
     ZI gh st mm -> frm0 fc' -> g_size gh <> 0 -> 0 < g_skip gh ->
     implM usegs (gz_zero_loop gops gfuel n gh true) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' (Z_to_bv 64 file) s1'
                a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 124484) fc' None mm (seg_rom usegs))).
  { intros n gh st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s1' t3' t4' t5' t6' F' fc'
           Hzi Hfc' Hsz Hsk.
    destruct n as [|n]; [cbn [gz_zero_loop]; rewrite gunr_munr; apply implM_unr|].
    pose proof Hzi as (Hzk & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk').
    pose proof Hzk as (Edir & Ep & Eps & Hsr & Hrr & Esk & Hsin & Hswt).
    pose proof Hok' as Hok''. gz_ok_parts Hok''.
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    cbn [gz_zero_loop].
    set (k := if g_size gh >? g_skip gh then g_skip gh else g_size gh).
    assert (Hk : 0 < k <= g_skip gh /\ k <= g_size gh).
    { unfold k. destruct (Z.gtb_spec (g_size gh) (g_skip gh)); lia. }
    pose proof Hfields as Hfields0.
    destruct Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
    rewrite F6 in Hhead.
    unfold implM. apply impl_from_evt.
    hide_impls.
    zstep. zstep. rewrite zx32_wz by lia. zstep.
    match goal with |- evt _ ?P _ => set (PR := P) end.
    (* both arms of [n = min(skip, size)] meet at 0x17e10 with n in s1 *)
    assert (RND : forall s1v, s1v = Z_to_bv 64 k ->
                  evt usegs PR
                    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' (Z_to_bv 64 file) s1v
                             (Z_to_bv 64 inp) (Z_to_bv 64 (g_size gh)) a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3' t4' t5' t6')
                        F' (Z_to_bv 64 124504) fc' None mm (seg_rom usegs))).
    { intros s1v Es1v. subst s1v PR.
      destruct (F1 Hsz) as (pin & Epin & Einp).
      assert (Hdl : zlen (b_data (g_in gh)) = 2 * g_size gh) by (rewrite (Hinlen Hsz), Emode'; reflexivity).
      assert (Hsep_in : file + 248 <= inp \/ inp + 2 * g_size gh <= file).
      { pose proof Hdisj as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ gh pin Hsz Epin) in D.
        cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
        rewrite <- Efile, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
      assert (Hin_r : 0 < inp /\ inp + 2 * g_size gh < 2 ^ 63).
      { pose proof Hrng as R. unfold gz_fp, gz_allocs, fp_of in R. rewrite (zf_owned_split _ _ gh pin Hsz Epin) in R.
        cbn [map fst snd] in R. apply Forall_inv_tail in R. apply Forall_inv in R. cbn [fst snd] in R.
        rewrite <- Einp, Hdl in R. lia. }
      (* [in] split at [k]: memset's bytes, and the tail it keeps *)
      pose proof Hmem as Hm. destruct Hm as (Hin & _). specialize (Hin Hsz).
      rewrite <- (firstn_skipn (Z.to_nat k) (b_data (g_in gh))) in Hin.
      unfold gz_bytes in Hin. rewrite map_app in Hin. apply u8arr_app in Hin. destruct Hin as [HinA HinB].
      assert (EkA : Z.of_nat (length (map (Z_to_bv 8) (firstn (Z.to_nat k) (b_data (g_in gh))))) = k)
        by (rewrite length_map, length_firstn; unfold zlen in Hdl; lia).
      rewrite EkA in HinB.
      set (bsA := map (Z_to_bv 8) (firstn (Z.to_nat k) (b_data (g_in gh)))) in *.
      hide_impls.
      zstep. zstep. rewrite (Z.mod_small k 4294967296) by lia.
      hide_impls.
      zstep. zstep. ileave.
      (* memset(in, 0, k): no step of the model *)
      lazymatch goal with |- implM _ ?Mo _ _ _ => refine (implM_pure tt (fun _ => Mo) st Q _ _) end.
      pose proof Henv' as HenvM.
      change (owned dblocks iblocks (Some gh)) with ((g_self gh, GZ_STATE_SIZE) :: gz_owned dblocks iblocks gh) in HenvM.
      rewrite (zf_owned_split _ _ gh pin Hsz Epin) in HenvM.
      eapply implM_bind.
      { pose proof (Hmemset [(g_self gh, GZ_STATE_SIZE)] (zf_rest dblocks iblocks gh) pin (zlen (b_data (g_in gh))) k 0
                      bsA ltac:(lia) ltac:(lia) EkA) as HM.
        unfold call_contract in HM. cbn [gzio_callee_pc_u] in HM.
        eapply HM.
        - exact HenvM.
        - split; [rewrite <- Einp; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
          split; [lia|]. split; [rewrite Hdl; lia|]. rewrite <- Einp. exact HinA.
        - rewrite sp_minus by lia. pose proof (Hcstk CMemset). lia.
        - rewrite sp_minus by lia. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc'. }
      intros [] st1 ms1 Hpost1.
      destruct Hpost1 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                          FF1 & fc1 & m1 & Ems & Hfc1 & Henv1 & Hfr1 & Hkp1 & HR1).
      subst ms1. destruct HR1 as [Ea0 Hzero].
      replace (ret_pc (Z_to_bv 64 124520)) with (Z_to_bv 64 124520) by (apply bv_eq; vm_compute; reflexivity).
      cbv beta.
      (* what memset kept: the state block, the tail of [in], gz_zero's frame *)
      assert (Hblk1 : agree_on mm m1 file GZ_STATE_SIZE).
      { eapply keeps_agree_iv; [exact Hkp1| right; left; reflexivity| cbn [fst snd]; rewrite <- Efile; lia|].
        cbn [fst snd]. rewrite <- Efile. lia. }
      pose proof (rw_cells_agree usegs mm m1 _ _ Hhead
                    ltac:(intros x Hx; apply Hblk1; cbn in Hx; unfold GZ_STATE_SIZE; lia)) as Hhead1.
      pose proof (rw_cells_agree usegs mm m1 _ _ Hzs
                    ltac:(intros x Hx; apply Hblk1; cbn in Hx; unfold GZ_STATE_SIZE; lia)) as Hzs1.
      assert (FR1 : rw_cells usegs m1 (bv_unsigned sp + -48) [CB 8 j0; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (rw_cells_agree usegs mm m1 _ _ FR'). intros x Hx. cbn in Hx.
        apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
      assert (HinB1 : u8arr usegs m1 (inp + k) (map (Z_to_bv 8) (skipn (Z.to_nat k) (b_data (g_in gh))))).
      { apply (u8arr_agree usegs mm m1 _ _ HinB).
        eapply keeps_agree_iv; [exact Hkp1| left; reflexivity| |].
        - rewrite <- Einp. lia.
        - rewrite length_map, length_skipn. unfold zlen in Hdl |- *. rewrite <- Einp. lia. }
      assert (Hin1 : u8arr usegs m1 inp (gz_bytes (lput (b_data (g_in gh)) 0 (zrep k 0)))).
      { rewrite lput_zeros by lia. unfold gz_bytes. rewrite map_app. apply (proj2 (u8arr_app _ _ _ _)). split.
        - rewrite Einp. exact Hzero.
        - rewrite length_map. change (Z.of_nat (length (zrep k 0))) with (zlen (zrep k 0)).
          rewrite zlen_zrep by lia. exact HinB1. }
      clear Hhead Hzs FR' HinA HinB HinB1.
      pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
      pose proof (keep_intro _ Hin1) as KHin1. clear Hin1.
      pose proof (munch_refl [(file, file + 184)] m1) as MUs. pose proof (wmono_refl usegs m1) as WMs.
      unfold implM. apply impl_from_evt.
      hide_impls.
      zstep. zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m2 end.
      (* the handle is [g2] now: [in] zeroed at its start, next_in = in, avail_in = k *)
      set (g1 := set_inb (lput (b_data (g_in gh)) 0 (zrep k 0)) gh).
      set (g2 := set_src (SrcIn 0) (set_ain k g1)).
      assert (Elen : zlen (lput (b_data (g_in gh)) 0 (zrep k 0)) = zlen (b_data (g_in gh)))
        by (apply lput_len; [lia| rewrite zlen_zrep by lia; lia]).
      unfold keep in KHin1.
      assert (Hin2 : u8arr usegs m2 inp (gz_bytes (lput (b_data (g_in gh)) 0 (zrep k 0)))).
      { eapply u8arr_transport; [exact KHin1| exact MUs| exact WMs|]. unfold gz_bytes. rewrite length_map. cbn.
        split; [| exact I]. unfold zlen in Elen, Hdl. lia. }
      assert (Hk12 : keeps usegs (zf_rest_ivs addr dblocks iblocks gh) mm m2).
      { apply (keeps_trans usegs _ mm m1 m2).
        - eapply keeps_sub; [exact Hkp1|]. apply not_outside_sub.
          apply Forall_cons.
          + exists (addr (g_self gh), addr (g_self gh) + GZ_STATE_SIZE). split; [right; left; reflexivity|].
            cbn [fst snd]. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB. lia.
          + apply Forall_forall. intros iv Hiv. exists iv. split; [| lia]. right. right. exact Hiv.
        - eapply zf_hzin_keeps; [exact Hsz| exact Epin| exact Hdisj| | exact WMs].
          eapply munch_weaken; [| exact MUs]. intros x Hx. cbn in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx.
          rewrite <- Efile in Hx. split; [lia| exact I]. }
      assert (Hrel2 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 file g2).
      { rewrite Efile.
        eapply (gz_rel_zin usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
                 mm m2 gh g2 nxt inp outp start (g_skip gh) ni inp no ti to how eof past rst ao pad0 pad1 p1 p2
                 nxt start skip no how eof past rst ao).
        - exact Hsz.
        - exact Hfields0.
        - exact Hmem.
        - rewrite <- Efile. exact Hz.
        - exact Hdisj.
        - exact Hrng.
        - exact Hk12.
        - rewrite <- Efile. exact Hhead1.
        - rewrite <- Efile. exact Hzs1.
        - refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj _ (conj _ (conj (proj1 F8) _)))))))).
          + reflexivity.
          + intros _. cbn. lia.
          + (* next_in = in, the round's zeros from its start *)
            intros _. split; [intros _; cbn; left; split; lia| intros Hs0; exfalso; exact (Hsz Hs0)].
        - exact Hin2.
        - intros _. exists 0. split; [reflexivity|]. split; [lia|]. cbn. rewrite Elen, Hdl. lia.
        - reflexivity.
        - reflexivity.
        - exact Elen.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      assert (Hin_b : In (file, file + 248)
                        (fp_of addr ([(g_self gh, GZ_STATE_SIZE)] ++ (pin, zlen (b_data (g_in gh)))
                                     :: zf_rest dblocks iblocks gh)))
        by (left; cbn; rewrite Efile; reflexivity).
      destruct (Lown c st1 m1 m2 _ (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo Henv1) as [Henv2 Hf2].
      { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
        pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
      { exact WMs. }
      { exact Hmi1. }
      assert (Eown : owned dblocks iblocks (Some g2)
                     = [(g_self gh, GZ_STATE_SIZE)] ++ (pin, zlen (b_data (g_in gh))) :: zf_rest dblocks iblocks gh).
      { change (owned dblocks iblocks (Some g2)) with ((g_self g2, GZ_STATE_SIZE) :: gz_owned dblocks iblocks g2).
        rewrite (zf_owned_split _ _ g2 pin Hsz Epin).
        replace (zlen (b_data (g_in g2))) with (zlen (b_data (g_in gh))) by exact (eq_sym Elen). reflexivity. }
      assert (Hzi2 : ZI g2 st1 m2).
      { split.
        { split; [exact Edir|]. split; [exact Ep|]. split; [exact Eps|].
          split; [intros _; exists 0; reflexivity|].
          split; [intros _ _; cbn; unfold in_off; cbn; lia|]. split; [exact Esk|].
          split; [intros _; exists 0; reflexivity| exact Hswt]. }
        split; [rewrite Eown; exact Henv2|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Ltrans _ _ _ _ _ _ _ _ _
                         (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H))
                         (Lmono _ _ _ _ _ _ _ [] [] Hf2 Hspm (fun x H => H))))|].
        split; [exact FR1|].
        split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
        split; [exact Hrel2|].
        split; [exact (zr_ok_round g1 k (zr_ok_inb gh _ Hok' Elen) ltac:(lia))|].
        split; [split; [intros E; exfalso; exact (Hsz E)| exact (proj2 Hfresh')]|].
        split; [exact Hmsg'| exact Houtk']. }
      hide_impls.
      zstep. zstep. zstep. ileave. rewrite gbind_mbind.
      hide_impls.
      eapply (CALLC g2 st1 m2 124544); [exact Hzi2| exact Hfc1| cbn; lia|].
      intros g3 r st3 m3 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' F'' fc''
             Hzi3 Hfc3 Hr Hain3 Esz3 Hnf3 Ep3 Esk3.
      replace (ret_pc (Z_to_bv 64 124544)) with (Z_to_bv 64 124544) by (apply bv_eq; vm_compute; reflexivity).
      cbv beta iota zeta.
      destruct Hr as [-> | ->]; [| exfalso; specialize (Hnf3 Hsz); discriminate Hnf3].
      change (0 =? -1) with false. cbv iota.
      rewrite Hain3, Z.sub_0_r.
      (* the round's zeros counted at 0x17e3c: x.pos + k, skip - k *)
      clear Hhead1 Hzs1 Hfields0 F1 F2 F3 F4 F5 F6 F7 F8 Hmem Hz Hdisj Hrng KHin1 MUs WMs Hin2 Hrel2 Henv2 Hf2 Hzi2
            Hk12 Eown.
      assert (Hsz3 : g_size g3 <> 0) by (rewrite (Esz3 Hsz); exact Hsz).
      assert (Hsk3 : k <= g_skip g3) by (rewrite Esk3; cbn; lia).
      pose proof Hzi3 as (Hzk3 & Henv3 & Hfr3 & FR3 & Efile3 & Efd3 & Emode3 & Hrel3 & Hok3 & Hfresh3 & Hmsg3
                          & Houtk3).
      pose proof Hzk3 as (Edir3 & Ep3' & Eps3 & Hsr3 & Hrr3 & Esk3' & Hsin3 & Hswt3).
      pose proof Hok3 as Hok3'. gz_ok_parts Hok3'.
      destruct Hrel3 as (nxt3 & inp3 & outp3 & start3 & skip3 & ni3 & no3 & ti3 & to3 & how3 & eof3 & past3 & rst3
                         & ao3 & pad03 & pad13 & p13 & p23 & Hhead3 & Hzs3 & Hfields3 & Hmem3 & Hz3 & Hdisj3 & Hrng3).
      unfold gz_head in Hhead3. unfold GZ_OFF_STRM, zs_head in Hzs3. rewrite Hain3 in Hzs3.
      pose proof Hfields3 as Hfields30. destruct Hfields3 as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
      rewrite G6 in Hhead3.
      destruct (G1 Hsz3) as (pin3 & Epin3 & Einp3).
      assert (Hdl3 : zlen (b_data (g_in g3)) = 2 * g_size g3) by (rewrite (Hinlen0 Hsz3), Emode3; reflexivity).
      assert (Hsep_in3 : file + 248 <= inp3 \/ inp3 + 2 * g_size g3 <= file).
      { pose proof Hdisj3 as D. unfold gz_fp, gz_allocs, fp_of in D.
        rewrite (zf_owned_split _ _ g3 pin3 Hsz3 Epin3) in D.
        cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
        rewrite <- Efile3, <- Einp3 in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl3 in D1. lia. }
      pose proof Hmem3 as Hm3. destruct Hm3 as (Hin3 & _). specialize (Hin3 Hsz3).
      pose proof (Lmi _ _ _ _ _ _ _ Henv3) as Hmi3.
      pose proof (keep_intro _ Hin3) as KHin3. clear Hin3.
      pose proof (munch_refl [(file, file + 184)] m3) as MUs3. pose proof (wmono_refl usegs m3) as WMs3.
      unfold implM. apply impl_from_evt.
      assert (Hpk3 : - POS_MAX <= x_pos (g_x g3) + k <= POS_MAX) by lia.
      assert (Hpk30 : - POS_MAX <= x_pos (g_x g3) <= POS_MAX) by lia.
      unfold POS_MAX in Hpk3, Hpk30.
      hide_impls.
      do 9 zstep. br_trap. do 6 zstep. br_trap. do 2 zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m4 end.
      match type of Hhead3 with context [bv_swrap 32 (k - ?u)] =>
        replace u with 0 in * by (vm_compute; reflexivity) end.
      assert (Ek : bv_swrap 32 (k - 0) mod 18446744073709551616 mod 4294967296 = k).
      { rewrite Z.sub_0_r, SysStep.swrap32_small by lia. rewrite !Z.mod_small by lia. reflexivity. }
      rewrite Ek in Hhead3. rewrite Ek.
      set (g4 := set_skip14 (g_skip g3 - k) (set_pos (x_pos (g_x g3) + k) g3)).
      unfold keep in KHin3.
      assert (Hin4 : u8arr usegs m4 inp3 (gz_bytes (b_data (g_in g3)))).
      { eapply u8arr_transport; [exact KHin3| exact MUs3| exact WMs3|]. unfold gz_bytes. rewrite length_map. cbn.
        split; [| exact I]. unfold zlen in Hdl3. lia. }
      assert (Hrel4 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m4 file g4).
      { rewrite Efile3.
        eapply (gz_rel_zin usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
                 m3 m4 g3 g4 nxt3 inp3 outp3 start3 (g_skip g3 - k) ni3 ni3 no3 ti3 to3 how3 eof3 past3 rst3 ao3
                 pad03 pad13 p13 p23 nxt3 start3 skip3 no3 how3 eof3 past3 rst3 ao3).
        - exact Hsz3.
        - exact Hfields30.
        - exact Hmem3.
        - rewrite <- Efile3. exact Hz3.
        - exact Hdisj3.
        - exact Hrng3.
        - eapply zf_hzin_keeps; [exact Hsz3| exact Epin3| exact Hdisj3| | exact WMs3].
          eapply munch_weaken; [| exact MUs3]. intros x Hx. cbn in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx.
          rewrite <- Efile3 in Hx. split; [lia| exact I].
        - rewrite <- Efile3. exact Hhead3.
        - rewrite <- Efile3. replace (s_ain (g_strm g4)) with 0 by (cbn; first [exact Hain3| symmetry; exact Hain3]).
          exact Hzs3.
        - refine (conj G1 (conj G2 (conj G3 (conj G4 (conj G5 (conj _ (conj G7 G8))))))). reflexivity.
        - exact Hin4.
        - intros Ha. exfalso. cbn in Ha. lia.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      assert (Hin_b3 : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some g3))))
        by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile3; reflexivity).
      destruct (Lown c st3 m3 m4 _ (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo Henv3) as [Henv4 Hf4].
      { eapply munch_weaken; [| exact MUs3]. intros x [_ Hx]. split; [| exact I].
        pose proof (outside_mem _ _ _ x Hin_b3 Hx). lia. }
      { exact WMs3. }
      { exact Hmi3. }
      assert (Hzi4 : ZI g4 st3 m4).
      { split.
        { split; [exact Edir3|]. split; [cbn; lia|]. split; [cbn; lia|].
          split; [intros Ha; cbn in Ha; lia|]. split; [intros _ Ha; cbn in Ha; lia|]. split; [exact Esk3'|].
          split; [exact Hsin3| exact Hswt3]. }
        split; [exact Henv4|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr3 (Lmono _ _ _ _ _ _ _ [] [] Hf4 Hspm (fun x H => H)))|].
        split; [exact FR3|].
        split; [exact Efile3|]. split; [exact Efd3|]. split; [exact Emode3|].
        split; [exact Hrel4|].
        split; [apply zr_ok_skip; [exact Hok3| unfold POS_MAX in *; lia| lia]|].
        split; [split; [intros E; exfalso; exact (Hsz3 E)| exact (proj2 Hfresh3)]|].
        split; [exact Hmsg3| exact Houtk3]. }
      hide_impls.
      zstep. first [if_lit | idtac].
      hide_impls.
      zstep. brf Kd.
      - (* all [skip] zeros in: 0 *)
        ileave.
        rewrite (proj2 (Z.eqb_eq (g_skip g4) 0) ltac:(cbn; lia)). cbv iota. rewrite gret_mret. apply implM_ret.
        hide_impls.
        zstep. zstep.
        hide_impls.
        apply (EPI g4 st3 m4 0); [exact Hzi4| exact Hfc3| left; reflexivity| intros _; cbn; lia
                                  | cbn; exact Hain3| intros _; reflexivity].
      - (* more zeros left: on to the loop with s3 = -1 *)
        hide_impls.
        zstep. ileave.
        rewrite (proj2 (Z.eqb_neq (g_skip g4) 0) ltac:(cbn; lia)). cbv iota.
        eapply LOOP; [exact Hzi4| exact Hfc3| cbn; exact Hsz3| cbn; lia]. }
    hide_impls.
    zstep. brf Kb.
    - apply RND. unfold k. rewrite !signed64_small in Kb by lia.
      destruct (Z.gtb_spec (g_size gh) (g_skip gh)); [reflexivity| lia].
    - zstep. apply RND. unfold k. rewrite !signed64_small in Kb by lia.
      destruct (Z.gtb_spec (g_size gh) (g_skip gh)); [lia| reflexivity]. }
  (* at 0x17de4, the buffers allocated: the pending input compressed first, if any *)
  assert (AINT : forall gh st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s1' t3' t4' t5' t6' : word)
                        (F' : bvmap 5 word) (fc' : bv 32),
     ZI gh st mm -> frm0 fc' -> g_size gh <> 0 -> 0 < g_skip gh ->
     implM usegs (gbind gops (if negb (s_ain (g_strm gh) =? 0) then gz_comp gops gfuel gh Z_NO_FLUSH
                              else gret gops (gh, 0))
                    (fun x => match x with
                              | (g1, r1) => if r1 =? -1 then gret gops (g1, -1)
                                            else gz_zero_loop gops gfuel gfuel g1 true
                              end)) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' (Z_to_bv 64 file) s1'
                a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 124456) fc' None mm (seg_rom usegs))).
  { intros gh st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s1' t3' t4' t5' t6' F' fc'
           Hzi Hfc' Hsz Hsk.
    pose proof Hzi as (Hzk & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk').
    pose proof Hzk as (Edir & Ep & Eps & Hsr & Hrr & Esk & Hsin & Hswt).
    pose proof Hok' as Hok''. gz_ok_parts Hok''.
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    assert (Hain31 : s_ain (g_strm gh) < 2 ^ 31).
    { destruct (Z.eq_dec (s_ain (g_strm gh)) 0) as [E|Ha]; [lia|].
      destruct (Hsr Ha) as [off Eoff]. pose proof Hmem as (_ & _ & Hus & _). specialize (Hus Ha). rewrite Eoff in Hus.
      specialize (Hrr Hsz Ha). unfold in_off in Hrr. rewrite Eoff in Hrr. lia. }
    unfold implM. apply impl_from_evt.
    hide_impls.
    zstep. rewrite sx32_wz by lia. zstep. brf Ka.
    - (* nothing pending *)
      assert (Ha0 : s_ain (g_strm gh) = 0) by (first [exact Ka| apply (mod64_int_eq_l _ 0 Ka); lia]).
      ileave. rewrite Ha0. change (negb (0 =? 0)) with false. cbv iota.
      rewrite gbind_mbind, gret_mret. apply implM_ret_bind. cbv beta iota. change (0 =? -1) with false. cbv iota.
      eapply FIRST; [exact Hzi| exact Hfc'| exact Hsz| exact Hsk].
    - assert (Ha : s_ain (g_strm gh) <> 0) by (first [exact Ka| intro E; apply Ka; rewrite E; reflexivity]).
      hide_impls.
      zstep. zstep. zstep. ileave.
      rewrite (proj2 (Z.eqb_neq _ _) Ha). change (negb false) with true. cbv iota. rewrite gbind_mbind.
      hide_impls.
      eapply (CALLC gh st mm 124476); [exact Hzi| exact Hfc'| exact Hain31|].
      intros g1 r st1 m1 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' F'' fc''
             Hzi1 Hfc1 Hr Hain1 Esz1 Hnf1 Ep1 Esk1.
      replace (ret_pc (Z_to_bv 64 124476)) with (Z_to_bv 64 124476) by (apply bv_eq; vm_compute; reflexivity).
      cbv beta iota.
      destruct Hr as [-> | ->].
      + change (0 =? -1) with false. cbv iota.
        unfold implM. apply impl_from_evt.
        hide_impls.
        zstep. zstep. first [if_lit | idtac]. ileave.
        eapply FIRST; [exact Hzi1| exact Hfc1| rewrite (Esz1 Hsz); exact Hsz| rewrite Esk1; exact Hsk].
      + (* -1: not once allocated *)
        exfalso. specialize (Hnf1 Hsz). discriminate Hnf1. }
  (* the prologue: the frame, the size test, gz_init when nothing is allocated *)
  pose proof Hf as Hfa. destruct Hfa as [[_ Hrel] _].
  pose proof Hrel as Hrel0. rewrite Hfile in Hrel0.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. clear Hzs Hfields Hmem Hz.
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_zero.
  unfold implM. apply impl_from_evt.
  hide_impls.
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as HAal. rewrite <- Hfile in HAal.
  rewrite ?gzw_wz.
  do 9 zstep. br_trap. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into mP end.
  assert (HenvP : forall O, env c s m O sp tp lo -> munch [(lo, bv_unsigned sp)] m mP -> wmono usegs m mP ->
                  mem_inv usegs mP -> env c s mP O (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo).
  { intros O HO HMU HWM HMI. eapply (Lpush c s m mP O sp _ tp lo HO); [rewrite sp_minus by lia; lia| |exact HWM| exact HMI].
    eapply munch_weaken; [| exact HMU]. intros x Hx. destruct Hx as [Hx1 _]. split; [exact Hx1| exact I]. }
  assert (Hrel1 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mP (addr (g_self g)) g).
  { apply (gz_rel_keep addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep (fun r => r) m mP g);
      [exact Hrel0| lia| |].
    - eapply disj_all_keeps; [exact MU| exact WM|]. unfold gz_fp. refine (Forall_impl _ _ Hss_all).
      intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *. split; [lia| exact I].
    - intros bs off ua Esrc Ha. destruct (Hsrc Ha) as [o Eo]. rewrite Eo in Esrc. discriminate Esrc. }
  assert (Hzi0 : ZI g s mP).
  { split.
    { split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [exact Hsrc|]. split; [exact Hrm|]. split; [intros _; reflexivity|]. split; intros Hx; exact Hx. }
    split; [exact (HenvP _ Henv MU WM Hmi)|].
    split; [exact (Lloc c s m mP sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia]))|].
    split; [exact FR|].
    split; [exact Hfile|]. split; [reflexivity|]. split; [exact Hmode|].
    split; [rewrite Hfile; exact Hrel1|]. split; [exact Hgok|]. split; [exact Hfresh|]. split; [exact Hmsgok| exact Houtok]. }
  rewrite sx32_wz by lia. zstep. brf Ksz.
  - (* buffers allocated: on at 0x17de4 *)
    assert (Hsz : g_size g <> 0) by (intro E; apply Ksz; rewrite E; reflexivity).
    ileave. rewrite (proj2 (Z.eqb_neq _ _) Hsz). rewrite gbind_mbind, gret_mret. apply implM_ret_bind.
    cbv beta iota. change (0 =? -1) with false. cbv iota.
    eapply AINT; [exact Hzi0| exact Hfc| exact Hsz| lia].
  - (* nothing allocated yet: gz_init, then on at 0x17de4 (or -1) *)
    destruct (proj1 Hfresh Ksz) as (Hain0 & Hz0).
    assert (Hout0 : g_direct g <> 0 -> b_ptr (g_out g) = None) by (intros Hd; exact (proj1 (proj2 Hfresh Hd))).
    hide_impls.
    zstep. zstep. ileave.
    rewrite (proj2 (Z.eqb_eq (g_size g) 0) Ksz). rewrite gbind_mbind.
    eapply implM_bind.
    { eapply (Hinit g file Ksz Hmode Hain0 Hz0 Hout0 Hmsgok).
      - exact (HenvP _ Henv MU WM Hmi).
      - split; [| reflexivity]. split; [split; [exact Hfile| rewrite Hfile; exact Hrel1]| exact Hok].
      - rewrite sp_minus by lia. lia.
      - rewrite sp_minus by lia. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc. }
    intros [g0 r0] st0 ms0 Hpost.
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
                       F0 & fc0 & m1 & Ems & Hfc0 & Henv1 & Hfr1 & Hkp1 & HR1).
    subst ms0. cbn [fst snd] in Henv1, HR1.
    destruct HR1 as ([[Ea0 Hgzf1] [Hfresh1 [Hmsg1 Houtk1]]] & Hr0 & Efd0 & Emode0 & Eain0 & Epos0 & Eseek0 & Eskip0
                     & Esrc0 & Edir0 & Esw0).
    subst b0.
    replace (ret_pc (Z_to_bv 64 124448)) with (Z_to_bv 64 124448) by (apply bv_eq; vm_compute; reflexivity).
    assert (FR1 : rw_cells usegs m1 (bv_unsigned sp + -48) [CB 8 j0; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (rw_cells_agree usegs mP m1 _ _ FR). intros x Hx. cbn in Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
    pose proof Hgzf1 as [[Hfile1 Hrel1'] Hok1]. destruct (Hok1 g0 eq_refl) as [Hgok1 _].
    assert (Hzi1 : ZI g0 st0 m1).
    { split.
      { split; [exact Edir0|]. split; [lia|]. split; [rewrite Epos0, Eskip0; reflexivity|].
        split; [intros Ha; exfalso; apply Ha; rewrite Eain0; exact Hain0|].
        split; [intros _ Ha; exfalso; apply Ha; rewrite Eain0; exact Hain0|].
        split; [intros E; exfalso; exact (E Ksz)|]. split; [intros [o Eo]; exists o; rewrite Esrc0; exact Eo| intros _; exact Esw0]. }
      split; [exact Henv1|].
      split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Lloc c s m mP sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia]))
                       (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H)))|].
      split; [exact FR1|].
      split; [exact Hfile1|]. split; [exact Efd0|]. split; [rewrite Emode0; exact Hmode|].
      split; [exact Hrel1'|]. split; [exact Hgok1|]. split; [exact Hfresh1|]. split; [exact Hmsg1| exact Houtk1]. }
    cbv beta iota.
    destruct Hr0 as [[-> Hsz0] | ->].
    + (* gz_init gave the buffers *)
      change (0 =? -1) with false. cbv iota.
      unfold implM. apply impl_from_evt.
      hide_impls.
      zstep. zstep. first [if_lit | idtac]. ileave.
      eapply AINT; [exact Hzi1| exact Hfc0| exact Hsz0| rewrite Eskip0; lia].
    + (* gz_init failed: -1 *)
      change (-1 =? -1) with true. cbv iota. rewrite gret_mret. apply implM_ret.
      hide_impls.
      zstep. zstep. first [if_lit | idtac].
      hide_impls.
      apply (EPI g0 st0 m1 (-1)); [exact Hzi1| exact Hfc0| right; reflexivity| intros E; discriminate E
                                  | rewrite Eain0; exact Hain0| intros E; exfalso; exact (E Ksz)].
Qed.

End Zero.
