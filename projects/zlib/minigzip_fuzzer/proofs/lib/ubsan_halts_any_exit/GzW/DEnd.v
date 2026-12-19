(** * GzW.DEnd — deflateEnd (0x17d9c) on gzio_fuzzer's image, as a call contract
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
(* reloc_lits: moved to the unpatched link (inv3) *)

    deflateEnd(strm): the stream checks (strm, zalloc, zfree, state non-NULL, state->strm == strm, a valid
    status), then TRY_FREE of pending_buf, head, prev and window, ZFREE of the state, each through strm->zfree
    (zlib's zcfree, [GzW.ZAlloc.zcfree_spec]), strm->state = NULL, and Z_DATA_ERROR if the status was BUSY,
    else Z_OK.  The model is [dend_act]: the frees in that order, then the code. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image Cells Step Frame SysStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import ZAlloc.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzCall.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_DEND : Z := (symaddr Symbols.Plain.s_deflateEnd).

Section DEnd.
Context {St ptr DS IS Cl : Type}.
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Hypothesis CPC_FREE : cpc_of CFree = (symaddr Symbols.Plain.s_free).
Hypothesis FREE : free_spec psegs gops cpc_of cstack_of addr env frame.
Hypothesis L_mi : law_mem_inv psegs env.
Hypothesis L_stk : law_stk psegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_own : law_own_write psegs addr env frame.
Hypothesis L_push : law_push psegs addr env.
Hypothesis L_pop : law_pop psegs env.
Hypothesis L_loc : law_frame_local psegs env frame.
Hypothesis L_trans : law_frame_trans frame.
Hypothesis L_mono : law_frame_mono frame.
Hypothesis L_above : law_frame_above frame.

Local Notation call := (call_contract psegs env frame).

(** TRY_FREE *)
Definition ofree (o : option ptr) : @M St unit := match o with Some p => gfree gops (Some p) | None => mret tt end.
Definition oblk (o : option ptr) (n : Z) : list (ptr * Z) := match o with Some p => [(p, n)] | None => [] end.
Definition oadr (o : option ptr) : Z := match o with Some p => addr p | None => 0 end.
Definition opos (o : option ptr) : Prop := match o with Some p => 0 < addr p < 2 ^ 63 | None => True end.

(** deflateEnd's frees, in its order, then [k] (what its caller does next) *)
Definition dend_actk {B : Type} (ob oh op ow : option ptr) (ps : ptr) (k : @M St B) : @M St B :=
  mbind (ofree ob) (fun _ => mbind (ofree oh) (fun _ => mbind (ofree op) (fun _ => mbind (ofree ow) (fun _ =>
  mbind (gfree gops (Some ps)) (fun _ => k))))).

(** ... then the code *)
Definition dend_act (ob oh op ow : option ptr) (ps : ptr) (rc : Z) : @M St Z := dend_actk ob oh op ow ps (mret rc).

Definition dend_rc (status : Z) : Z := if status =? 113 then Z_DATA_ERROR else Z_OK.

Hypothesis L_refl : law_frame_refl frame.

Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
  lazymatch goal with
  | |- ITree.impl _ _ (?c ?s) (ITree.epost (fun p => ?Q (fst p) (snd p))) ?ms => change (implM psegs c s Q ms)
  | _ => idtac
  end.

Lemma owned_in_shrink : forall O lo hi lo' hi', owned_in addr O [(lo, hi)] -> lo <= lo' -> hi' <= hi ->
  owned_in addr O [(lo', hi')].
Proof.
  intros O lo hi lo' hi' OW H1 H2. unfold owned_in in *. apply Forall_cons_iff in OW.
  destruct OW as [(a & b & Hin & Ha & Hb) _]. cbn in Ha, Hb.
  apply Forall_cons; [exists a, b; split; [exact Hin| cbn; lia]| apply Forall_nil].
Qed.

(** Cells inside what the gz layer still owns survive a callee that keeps it. *)
Lemma cells_keep : forall O' A cs m m', owned_in addr O' [(A, A + Z.of_nat (cells_size cs))] ->
  keeps psegs (fp_of addr O') m m' -> rw_cells psegs m A cs -> rw_cells psegs m' A cs.
Proof.
  intros O' A cs m m' OW KP H. unfold owned_in in OW. apply Forall_cons_iff in OW.
  destruct OW as [(lo' & hi' & Hin & H1 & H2) _]. cbn in H1, H2.
  apply (GzCall.rw_cells_agree psegs m m' _ _ H).
  eapply GzCall.keeps_agree_iv; [exact KP| exact Hin| lia| lia].
Qed.

Ltac keep_cells H KP OW :=
  eapply cells_keep; [eapply owned_in_shrink; [exact OW| lia| cbn [cells_size csize]; lia]| exact KP| exact H].

Lemma implM_tt : forall {B : Type} (k : @M St B) s Q ms, implM psegs k s Q ms -> implM psegs (mbind (mret tt) (fun _ => k)) s Q ms.
Proof. intros B k s Q ms H. exact H. Qed.

Ltac ret_lit := lazymatch goal with
  | |- context [ret_pc (wz ?z)] => replace (ret_pc (wz z)) with (wz z) by (apply bv_eq; vm_compute; reflexivity)
  end.

(** One TRY_FREE site, at its beqz [pcB] with a2 = the block pointer (a0 = s1 = strm, a1 = state, a3 = zfree):
    NULL skips to [pcC], else zfree(opaque, p) and back (a0 = strm, a1 = state, a3 = zfree) at [pcC]. *)
Definition dend_site (pcB pcC : Z) : Prop :=
  forall (B : Type) (o : option ptr) (O' : list (ptr * Z)) (k : @M St B) (Q : B -> St -> machine_state -> Prop)
    (S : Z) (ps : ptr) (opq : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  0 < S -> S + 112 < 2 ^ 63 -> owned_in addr O' [(S, S + 112)] ->
  opos o ->
  env c s m (oblk o 65536 ++ O') sp tp lo ->
  rw_cells psegs m (S + 56) [C8 (wz (addr ps)); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 opq] ->
  lo <= bv_unsigned sp - cstack_of CFree -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  (forall (s' : St) (m' : mem) (ra' t0' t1' t2' a2' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     env c s' m' O' sp tp lo -> frame c s s' m m' sp [] -> keeps psegs (fp_of addr O') m m' -> frm0 fc' ->
     rw_cells psegs m' (S + 56) [C8 (wz (addr ps)); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 opq] ->
     implM psegs k s' Q (MS (mkR ra' sp gp tp t0' t1' t2' s0 (wz S) (wz S) (wz (addr ps)) a2' (wz Z_ZCFREE) a4' a5' a6' a7'
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (wz pcC) fc' None m' (seg_rom psegs))) ->
  implM psegs (mbind (ofree o) (fun _ => k)) s Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz S) (wz S) (wz (addr ps)) (wz (oadr o)) (wz Z_ZCFREE) a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz pcB) fc None m (seg_rom psegs)).

Ltac dend_site_tac :=
  unfold dend_site;
  intros B o O' k Q S ps opq c s m lo ra sp gp tp t0 t1 t2 s0 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc;
  intros HS0 HS63 OWS HP ENV ZS LOSP SP16 FRM K;
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI;
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia);
  destruct o as [p|]; cbn [opos oadr ofree oblk app] in *;
  [ unfold implM; apply impl_from_evt;
    zstep; let K1 := fresh "K1" in if_cases K1; zify_cond K1; [rewrite ?unsigned_lit in K1 by lia; lia|];
    zstep; zstep; zstep; ret_lit;
    ileave; eapply implM_bind;
    [ eapply (zcfree_spec gops cpc_of cstack_of addr env frame CPC_FREE FREE [] O' p 65536);
      [exact ENV| reflexivity| exact LOSP| exact SP16| exact FRM]|];
    let r := fresh "r" in let s1 := fresh "s1" in let ms1 := fresh "ms1" in let Hpost := fresh "Hpost" in
    intros r s1 ms1 Hpost;
    destruct Hpost as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' &
                       F1 & fc1 & m2 & Ems & Hfc1 & Henv1 & Hfr1 & Hkp1 & _);
    subst ms1; cbn [app] in Henv1, Hkp1; ret_lit;
    assert (ZS2 : rw_cells psegs m2 (S + 56) [C8 (wz (addr ps)); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 opq])
      by keep_cells ZS Hkp1 OWS;
    pose proof (L_mi _ _ _ _ _ _ _ Henv1) as MI2;
    unfold implM; apply impl_from_evt;
    zstep; zstep; zstep;
    ileave; apply K; [exact Henv1| exact Hfr1| exact Hkp1| exact Hfc1| exact ZS2]
  | apply implM_tt; unfold implM; apply impl_from_evt;
    zstep; replace (bv_eqb (wz 0) (wz 0)) with true by (vm_compute; reflexivity); cbv_concl_iota;
    ileave; apply K; [exact ENV| apply L_refl| apply GzCall.keeps_refl| exact FRM| exact ZS] ].

(** TRY_FREE(pending_buf) / (head) / (prev) / (window) *)
Lemma dend_site1 : dend_site (symaddr (Symbols.Plain.s_deflateEnd + 0x64)%Z) (symaddr (Symbols.Plain.s_deflateEnd + 0x80)%Z). Proof. dend_site_tac. Qed.
Lemma dend_site2 : dend_site (symaddr (Symbols.Plain.s_deflateEnd + 0x84)%Z) (symaddr (Symbols.Plain.s_deflateEnd + 0xa0)%Z). Proof. dend_site_tac. Qed.
Lemma dend_site3 : dend_site (symaddr (Symbols.Plain.s_deflateEnd + 0xa4)%Z) (symaddr (Symbols.Plain.s_deflateEnd + 0xc0)%Z). Proof. dend_site_tac. Qed.
Lemma dend_site4 : dend_site (symaddr (Symbols.Plain.s_deflateEnd + 0xc4)%Z) (symaddr (Symbols.Plain.s_deflateEnd + 0xe0)%Z). Proof. dend_site_tac. Qed.

Lemma owned_in_incl : forall O O' W, incl (fp_of addr O) (fp_of addr O') -> owned_in addr O W -> owned_in addr O' W.
Proof.
  intros O O' W HI OW. unfold owned_in in *. refine (Forall_impl _ _ OW). intros iv (a & b & Hin & H1 & H2).
  exists a, b. split; [apply HI; exact Hin| split; assumption].
Qed.

Lemma owned_in_blk : forall O p n, In (p, n) O -> owned_in addr O [(addr p, addr p + n)].
Proof.
  intros O p n Hin. unfold owned_in. apply Forall_cons; [| apply Forall_nil].
  exists (addr p), (addr p + n). split; [| cbn; lia].
  unfold fp_of. exact (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) O (p, n) Hin).
Qed.

Ltac incl_tail := unfold fp_of; rewrite ?map_app; cbn [map]; repeat first [apply incl_appr | apply incl_tl]; apply incl_refl.
Ltac in_ps := repeat (apply in_or_app; right); left; reflexivity.

(** Kept intervals inside what the gz layer still owns, or above a stack pointer the callees keep. *)
Lemma keeps_mix : forall Ow (spz : Z) Kx m m', Forall (fun iv => owned_in addr Ow [iv] \/ spz <= fst iv) Kx ->
  keeps psegs (fp_of addr Ow) m m' -> (forall x : word, spz <= bv_unsigned x -> m' x = m x) -> keeps psegs Kx m m'.
Proof.
  intros Ow spz Kx m m' HK KP AB x Hx.
  destruct (GzCall.not_outside_in _ _ Hx) as (a & b & Hin & Hab).
  rewrite Forall_forall in HK. destruct (HK _ Hin) as [OW|H]; cbn [fst] in *.
  - apply KP. unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin' & H1 & H2) _].
    cbn [fst snd] in H1, H2.
    exact (GzCall.inside_K _ (bv_unsigned x) 1 lo' hi' Hin' ltac:(lia) ltac:(lia) (bv_unsigned x) ltac:(lia)).
  - assert (E : m' x = m x) by (apply AB; lia). split; [exact E|]. unfold wview. rewrite E. exact (fun H => H).
Qed.

(** Kept intervals inside owned allocations or above sp miss the free stack. *)
Lemma kept_disj_stack : forall c s m O Ow sp tp lo Kx, env c s m O sp tp lo -> incl (fp_of addr Ow) (fp_of addr O) ->
  Forall (fun iv => owned_in addr Ow [iv] \/ bv_unsigned sp <= fst iv) Kx -> disj_all [(lo, bv_unsigned sp)] Kx.
Proof.
  intros c s m O Ow sp tp lo Kx E HI HK. pose proof (L_sep _ _ _ _ _ _ _ E) as SEP. rewrite Forall_forall in SEP.
  unfold disj_all. refine (Forall_impl _ _ HK). intros [a b] [OW|H]; cbn [fst snd disjoint_from] in *.
  - unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin & H1 & H2) _].
    cbn [fst snd] in H1, H2. specialize (SEP _ (HI _ Hin)). cbn [fst snd] in SEP. split; [lia| exact I].
  - split; [lia| exact I].
Qed.

Ltac own_blk E p n H :=
  lazymatch type of E with env _ _ _ ?O _ _ _ => assert (H : owned_in addr O [(addr p, addr p + n)]) by (apply owned_in_blk; in_ps) end.

Ltac if_lit :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota
  end.

(** deflateEnd as a call in its caller's code: the frees, then whatever the caller's model does next ([k]), from
    deflateEnd's return (the caller's registers back, a0 its code, strm->state NULL). *)
Lemma dend_callK : forall {B : Type} (k : @M St B) (Q : B -> St -> machine_state -> Prop)
    (Orest : list (ptr * Z)) (S status : Z) (ob oh op ow : option ptr) (ps : ptr) (opq jws : word)
    (h1 : list byte) (Kx : list (Z * Z))
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z),
  (status = 42 \/ status = 57 \/ status = 113 \/ status = 666) ->
  0 < S -> S + 112 < 2 ^ 63 -> 0 < addr ps -> addr ps + 5968 < 2 ^ 63 -> owned_in addr Orest [(S, S + 112)] ->
  Forall (fun iv => owned_in addr Orest [iv] \/ bv_unsigned sp <= fst iv) Kx -> disj_all [(S + 56, S + 64)] Kx ->
  opos ob -> opos oh -> opos op -> opos ow ->
  env c s m (oblk ob 65536 ++ oblk oh 65536 ++ oblk op 65536 ++ oblk ow 65536 ++ (ps, 5968) :: Orest) sp tp lo ->
  rw_cells psegs m (S + 56) [C8 (wz (addr ps)); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 opq] ->
  rw_cells psegs m (addr ps) [C8 (wz S); C4 (wz status); CB 4 h1; C8 (wz (oadr ob))] ->
  rw_cells psegs m (addr ps + 96) [C8 (wz (oadr ow)); C8 jws; C8 (wz (oadr op)); C8 (wz (oadr oh))] ->
  lo <= bv_unsigned sp - 32 - cstack_of CFree -> 0 <= cstack_of CFree -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  (forall (s' : St) (m' : mem) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word)
          (fc' : bv 32),
     env c s' m' Orest sp tp lo -> frame c s s' m m' sp [] -> keeps psegs Kx m m' -> frm0 fc' ->
     rw_cells psegs m' (S + 56) [C8 (wz 0); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 opq] -> a0' = gzw (dend_rc status) ->
     implM psegs k s' Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9
                                 s10 s11 t3' t4' t5' t6') F' (ret_pc ra) fc' None m' (seg_rom psegs))) ->
  implM psegs (dend_actk ob oh op ow ps k) s Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_DEND) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros HST HS0 HS63 HP0 HP63 OWS KO KD OPb OPh OPp OPw ENV ZS GA GW LOSP HCF SP16 FRM KC.
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as STK. pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  (* the stream and the state block lie outside the free stack *)
  pose proof (L_sep _ _ _ _ _ _ _ ENV) as SEP. rewrite Forall_forall in SEP.
  assert (SEPP : addr ps + 5968 <= lo \/ bv_unsigned sp <= addr ps).
  { apply (SEP (addr ps, addr ps + 5968)). unfold fp_of. rewrite map_app, map_app, map_app, map_app. cbn [map].
    apply in_or_app; right. apply in_or_app; right. apply in_or_app; right. apply in_or_app; right. left. reflexivity. }
  assert (SEPS : S + 112 <= lo \/ bv_unsigned sp <= S).
  { unfold owned_in in OWS. apply Forall_cons_iff in OWS. destruct OWS as [(lo' & hi' & Hin & H1 & H2) _]. cbn in H1, H2.
    assert (Hin' : In (lo', hi') (fp_of addr (oblk ob 65536 ++ oblk oh 65536 ++ oblk op 65536 ++ oblk ow 65536 ++ (ps, 5968) :: Orest))).
    { unfold fp_of. rewrite map_app, map_app, map_app, map_app. cbn [map].
      apply in_or_app; right. apply in_or_app; right. apply in_or_app; right. apply in_or_app; right. right. exact Hin. }
    specialize (SEP _ Hin'). cbn in SEP. lia. }
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUP : bv_unsigned (wz (addr ps)) = addr ps) by (apply unsigned_lit; lia).
  unfold implM. apply impl_from_evt. unfold Z_DEND.
  zstep. zstep. if_cases K1; zify_cond K1; [rewrite ?unsigned_lit in K1 by lia; lia|].
  zstep. zstep. if_cases K2; zify_cond K2; [rewrite ?unsigned_lit in K2 by lia; vm_compute in K2; discriminate K2|].
  zstep. zstep. if_cases K3; zify_cond K3; [rewrite ?unsigned_lit in K3 by lia; vm_compute in K3; discriminate K3|].
  zstep. zstep. if_cases K4; zify_cond K4; [rewrite ?unsigned_lit in K4 by lia; lia|].
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat STK.
  zstep. zstep. zstep. zstep.
  zstep. zstep. if_cases K5; zify_cond K5; [exfalso; apply K5; reflexivity|].
  zstep.
  (* the frame is pushed: env at sp - 32, what the push did to the caller *)
  assert (EUSP : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
    by (destruct STK as (STK0 & _); apply unsigned_lit; lia).
  assert (LOSPp : lo <= bv_unsigned (wz (bv_unsigned sp + -32)) - cstack_of CFree) by (rewrite EUSP; lia).
  assert (SPp : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite EUSP. replace (bv_unsigned sp - 32) with (bv_unsigned sp + (-2) * 16) by lia. rewrite Z.mod_add by lia. exact SP16. }
  assert (ENVp : env c s m0 (oblk ob 65536 ++ oblk oh 65536 ++ oblk op 65536 ++ oblk ow 65536 ++ (ps, 5968) :: Orest)
                   (wz (bv_unsigned sp + -32)) tp lo).
  { destruct STK as (STK0 & _). eapply (L_push c s m m0 _ sp _ tp lo ENV).
    - rewrite EUSP. lia.
    - eapply munch_weaken; [| exact MU]. intros x Hx. destruct Hx as [Hx1 _]. split; [exact Hx1| exact I].
    - exact WM.
    - exact MI. }
  pose proof (L_loc c s m m0 sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia])) as FR0.
  pose proof (GzCall.disj_all_keeps psegs _ Kx m m0 MU WM
                (kept_disj_stack c s m _ Orest sp tp lo Kx ENV ltac:(incl_tail) KO)) as KX0.
  destruct HST as [E|[E|[E|E]]]; subst status;
  [ zstep; zstep; zstep; if_lit; zstep; zstep; if_lit; zstep; zstep; if_lit
  | zstep; zstep; zstep; if_lit; zstep; zstep; zstep; zstep; zstep; if_lit
  | zstep; zstep; zstep; if_lit; zstep; zstep; zstep; zstep; zstep; if_lit
  | zstep; zstep; zstep; if_lit; zstep; zstep; if_lit ].
  (* TRY_FREE(pending_buf) *)
  all: zstep; zstep; ileave; unfold dend_actk.
  all: eapply (dend_site1 _ ob (oblk oh 65536 ++ oblk op 65536 ++ oblk ow 65536 ++ (ps, 5968) :: Orest));
         [lia| lia| apply (owned_in_incl Orest); [incl_tail| exact OWS]| exact OPb| exact ENVp| exact ZS| exact LOSPp| exact SPp| exact FRM|].
  all: intros sA mA raA t0A t1A t2A a2A a4A a5A a6A a7A t3A t4A t5A t6A FA fcA ENVA FRA KPA FCA ZSA.
  all: own_blk ENVA ps 5968 OWPA.
  all: assert (GWA : rw_cells psegs mA (addr ps + 96) [C8 (wz (oadr ow)); C8 jws; C8 (wz (oadr op)); C8 (wz (oadr oh))])
         by keep_cells GW KPA OWPA.
  all: assert (KPcA : keeps psegs (fp_of addr Orest) m0 mA) by (eapply GzCall.keeps_incl; [exact KPA| incl_tail]).
  all: pose proof (L_mi _ _ _ _ _ _ _ ENVA) as MIA.
  (* TRY_FREE(head) *)
  all: unfold implM; apply impl_from_evt; zstep; ileave.
  all: eapply (dend_site2 _ oh (oblk op 65536 ++ oblk ow 65536 ++ (ps, 5968) :: Orest));
         [lia| lia| apply (owned_in_incl Orest); [incl_tail| exact OWS]| exact OPh| exact ENVA| exact ZSA| exact LOSPp| exact SPp| exact FCA|].
  all: intros sB mB raB t0B t1B t2B a2B a4B a5B a6B a7B t3B t4B t5B t6B FB fcB ENVB FRB KPB FCB ZSB.
  all: own_blk ENVB ps 5968 OWPB.
  all: assert (GWB : rw_cells psegs mB (addr ps + 96) [C8 (wz (oadr ow)); C8 jws; C8 (wz (oadr op)); C8 (wz (oadr oh))])
         by keep_cells GWA KPB OWPB.
  all: assert (KPcB : keeps psegs (fp_of addr Orest) m0 mB)
         by (eapply GzCall.keeps_trans; [exact KPcA| eapply GzCall.keeps_incl; [exact KPB| incl_tail]]).
  all: pose proof (L_trans _ _ _ _ _ _ _ _ _ FRA FRB) as FRcB.
  all: pose proof (L_mi _ _ _ _ _ _ _ ENVB) as MIB.
  (* TRY_FREE(prev) *)
  all: unfold implM; apply impl_from_evt; zstep; ileave.
  all: eapply (dend_site3 _ op (oblk ow 65536 ++ (ps, 5968) :: Orest));
         [lia| lia| apply (owned_in_incl Orest); [incl_tail| exact OWS]| exact OPp| exact ENVB| exact ZSB| exact LOSPp| exact SPp| exact FCB|].
  all: intros sC mC raC t0C t1C t2C a2C a4C a5C a6C a7C t3C t4C t5C t6C FC fcC ENVC FRC KPC FCC ZSC.
  all: own_blk ENVC ps 5968 OWPC.
  all: assert (GWC : rw_cells psegs mC (addr ps + 96) [C8 (wz (oadr ow)); C8 jws; C8 (wz (oadr op)); C8 (wz (oadr oh))])
         by keep_cells GWB KPC OWPC.
  all: assert (KPcC : keeps psegs (fp_of addr Orest) m0 mC)
         by (eapply GzCall.keeps_trans; [exact KPcB| eapply GzCall.keeps_incl; [exact KPC| incl_tail]]).
  all: pose proof (L_trans _ _ _ _ _ _ _ _ _ FRcB FRC) as FRcC.
  all: pose proof (L_mi _ _ _ _ _ _ _ ENVC) as MIC.
  (* TRY_FREE(window) *)
  all: unfold implM; apply impl_from_evt; zstep; ileave.
  all: eapply (dend_site4 _ ow ((ps, 5968) :: Orest));
         [lia| lia| apply (owned_in_incl Orest); [incl_tail| exact OWS]| exact OPw| exact ENVC| exact ZSC| exact LOSPp| exact SPp| exact FCC|].
  all: intros sD mD raD t0D t1D t2D a2D a4D a5D a6D a7D t3D t4D t5D t6D FD fcD ENVD FRD KPD FCD ZSD.
  all: assert (KPcD : keeps psegs (fp_of addr Orest) m0 mD)
         by (eapply GzCall.keeps_trans; [exact KPcC| eapply GzCall.keeps_incl; [exact KPD| incl_tail]]).
  all: pose proof (L_trans _ _ _ _ _ _ _ _ _ FRcC FRD) as FRcD.
  all: pose proof (L_mi _ _ _ _ _ _ _ ENVD) as MID.
  (* ZFREE(state) *)
  all: unfold implM; apply impl_from_evt.
  all: zstep; zstep; zstep; zstep; ret_lit; ileave.
  all: eapply implM_bind; [eapply (zcfree_spec gops cpc_of cstack_of addr env frame CPC_FREE FREE [] Orest ps 5968);
                           [exact ENVD| reflexivity| exact LOSPp| exact SPp| exact FCD]|].
  all: intros rE sE msE HpE.
  all: destruct HpE as (t0E & t1E & t2E & a0E & a1E & a2E & a3E & a4E & a5E & a6E & a7E & t3E & t4E & t5E & t6E &
                        FE & fcE & mE & EmsE & FCE & ENVE & FRE & KPE & _).
  all: subst msE; cbn [app] in ENVE, KPE; ret_lit.
  all: pose proof (L_trans _ _ _ _ _ _ _ _ _ FRcD FRE) as FRcE.
  all: assert (KPcE : keeps psegs (fp_of addr Orest) m0 mE) by (eapply GzCall.keeps_trans; [exact KPcD| exact KPE]).
  all: assert (ZSE : rw_cells psegs mE (S + 56) [C8 (wz (addr ps)); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 opq])
         by keep_cells ZSD KPE OWS.
  all: pose proof (L_mi _ _ _ _ _ _ _ ENVE) as MIE.
  (* the saved registers survive the calls: they keep everything above sp - 32 *)
  all: apply (GzCall.rw_cells_agree psegs m0 mE) in FR;
         [| intros x Hx; apply (L_above _ _ _ _ _ _ _ x FRcE); [rewrite EUSP; cbn [cells_size csize Nat.add] in Hx; lia| exact I]].
  (* strm->state = Z_NULL, the code, the epilogue *)
  all: unfold implM; apply impl_from_evt.
  all: pose proof (munch_refl [(S + 56, S + 64)] mE) as MUE; pose proof (wmono_refl psegs mE) as WME.
  all: zstep.
  all: assert (Eb : Z_to_le_bytes 8 0 = cbytes (C8 (wz 0))) by (vm_compute; reflexivity).
  all: rewrite Eb.
  all: destruct (GzCall.store_cell psegs mE (S + 56) _ 0 _ (C8 (wz 0)) [(S + 56, S + 64)] ZSE eq_refl eq_refl I MIE)
         as (ZSF & MUF & WMF & MIF); [cbn; left; lia|].
  all: pose proof (rw_cells_frame psegs mE _ _ (S + 56 + Z.of_nat 0) (cbytes (C8 (wz 0))) FR ltac:(lia)
                     ltac:(cbn; lia) ltac:(cbn; lia)) as FRF.
  all: remember (write_to_mem mE (wa (S + 56 + Z.of_nat 0)) (cbytes (C8 (wz 0)))) as mF eqn:EmF.
  all: cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add] in ZSF.
  all: clear FR.
  all: zstep; zstep; zstep; zstep.
  all: zstep; zstep; zstep; zstep; zstep; zstep.
  all: subst mF.
  (* the return *)
  all: ileave.
  all: assert (OWS' := OWS); unfold owned_in in OWS'; apply Forall_cons_iff in OWS';
       destruct OWS' as [(loS & hiS & HinS & HS1 & HS2) _]; cbn [fst snd] in HS1, HS2.
  all: assert (MUO : munch ((lo, bv_unsigned (wz (bv_unsigned sp + -32))) :: fp_of addr Orest) mE
                       (write_to_mem mE (wa (S + 56 + Z.of_nat 0)) (cbytes (C8 (wz 0)))))
         by (eapply munch_weaken; [| exact MUF]; intros y [_ Hy]; pose proof (GzCall.outside_mem _ _ _ y HinS Hy) as Hn;
             cbn [outside]; split; [lia| exact I]).
  all: destruct (L_own _ _ _ _ _ _ _ _ ENVE MUO WMF MIF) as [ENVF FRF6].
  all: pose proof (stk_of_rw_cells psegs _ _ _ FRF) as STKF.
  all: assert (STKF' : stk psegs (write_to_mem mE (wa (S + 56 + Z.of_nat 0)) (cbytes (C8 (wz 0))))
                         (bv_unsigned (wz (bv_unsigned sp + -32))) (bv_unsigned sp))
         by (rewrite EUSP; destruct STKF as (X1 & X2 & X3); split; [lia|]; split; [lia|];
             intros a Ha; apply X3; cbn [cells_size csize] in *; lia).
  all: eapply KC;
       [ exact (L_pop _ _ _ _ _ _ _ _ _ _ _ ENVF ENV ltac:(rewrite EUSP; lia) STKF')
       | eapply L_trans; [eapply L_trans; [exact FR0|]|];
         [ exact (L_mono _ _ _ _ _ sp _ [] [] FRcE ltac:(rewrite EUSP; lia) (fun x H => H))
         | exact (L_mono _ _ _ _ _ sp _ [] [] FRF6 ltac:(rewrite EUSP; lia) (fun x H => H)) ]
       | eapply GzCall.keeps_trans; [eapply GzCall.keeps_trans; [exact KX0|]|];
         [ exact (keeps_mix Orest (bv_unsigned sp) Kx m0 mE KO KPcE
                    (fun x Hx => L_above _ _ _ _ _ _ _ x FRcE ltac:(rewrite EUSP; lia) I))
         | exact (GzCall.disj_all_keeps psegs _ Kx _ _ MUF WMF KD) ]
       | exact FCE
       | exact ZSF
       | apply bv_eq; vm_compute; reflexivity ].
Qed.

(** deflateEnd as a call contract: [dend_act]'s frees, then its code, in [gz_post] *)
Lemma dend_call : forall (Orest : list (ptr * Z)) (S status : Z) (ob oh op ow : option ptr) (ps : ptr) (opq jws : word)
    (h1 : list byte) (Kx : list (Z * Z))
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z),
  (status = 42 \/ status = 57 \/ status = 113 \/ status = 666) ->
  0 < S -> S + 112 < 2 ^ 63 -> 0 < addr ps -> addr ps + 5968 < 2 ^ 63 -> owned_in addr Orest [(S, S + 112)] ->
  Forall (fun iv => owned_in addr Orest [iv] \/ bv_unsigned sp <= fst iv) Kx -> disj_all [(S + 56, S + 64)] Kx ->
  opos ob -> opos oh -> opos op -> opos ow ->
  env c s m (oblk ob 65536 ++ oblk oh 65536 ++ oblk op 65536 ++ oblk ow 65536 ++ (ps, 5968) :: Orest) sp tp lo ->
  rw_cells psegs m (S + 56) [C8 (wz (addr ps)); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 opq] ->
  rw_cells psegs m (addr ps) [C8 (wz S); C4 (wz status); CB 4 h1; C8 (wz (oadr ob))] ->
  rw_cells psegs m (addr ps + 96) [C8 (wz (oadr ow)); C8 jws; C8 (wz (oadr op)); C8 (wz (oadr oh))] ->
  lo <= bv_unsigned sp - 32 - cstack_of CFree -> 0 <= cstack_of CFree -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  implM psegs (dend_act ob oh op ow ps (dend_rc status)) s
    (gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] Kx (fun _ => Orest)
       (fun rc _ m' a0' => a0' = gzw rc
          /\ rw_cells psegs m' (S + 56) [C8 (wz 0); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 opq]))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_DEND) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros HST HS0 HS63 HP0 HP63 OWS KO KD OPb OPh OPp OPw ENV ZS GA GW LOSP HCF SP16 FRM.
  unfold dend_act. eapply dend_callK; try eassumption.
  intros s' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' ENV' FR' KP' FC' ZS' EA.
  apply implM_ret. apply evt_done. unfold gz_post.
  exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc', m'.
  split; [reflexivity|]. split; [exact FC'|]. split; [exact ENV'|]. split; [exact FR'|]. split; [exact KP'|].
  split; [exact EA| exact ZS'].
Qed.

End DEnd.
