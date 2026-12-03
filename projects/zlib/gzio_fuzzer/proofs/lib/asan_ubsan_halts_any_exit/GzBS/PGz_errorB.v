(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB KitB WalkB RtCalleesB IcptSnB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import UTrapB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import KitBW GzWriteCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB GzWalkAS.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac zfix :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?k)) _) =>
      replace (Z_to_le_bytes 8 k) with (le8 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?k)) _) =>
      replace (Z_to_le_bytes 4 k) with (le4 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | _ => idtac
  end.

Local Ltac zs0 := zstep; zfix.

(** The shadow granule bound of [a]. *)
Local Ltac hb a :=
  let Hb := fresh "Hb" in
  assert (Hb : 0 <= a ≫ 3 < 2 ^ 60)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia|];
        apply Z.div_lt_upper_bound; lia).

(** The (zero) shadow byte of [a] in memory [mm], from [acc] over the state block. *)
Local Ltac rd HACC mm a :=
  let SH := fresh "SH" in let RD := fresh "RD" in
  pose proof (acc_zero_byte mm _ _ a HACC ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound a 8 ltac:(lia)); lia) ltac:(lia)) as SH;
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH ltac:(cbn; lia)) as RD;
  rewrite Z.add_0_r in RD; cbn [firstn skipn] in RD; clear SH.

(** A C int compared through its 64-bit pattern (GzP.GzLibP's). *)
(* (rdnow, below in the section, re-reads a shadow byte after head stores.) *)
Lemma ge_mod64_inj : forall v k, - 2 ^ 31 <= v < 2 ^ 31 -> - 2 ^ 31 <= k < 2 ^ 31 ->
  v mod 18446744073709551616 = k mod 18446744073709551616 -> v = k.
Proof.
  intros v k Hv Hk E.
  pose proof (Z.div_mod v 18446744073709551616 ltac:(lia)) as Dv.
  pose proof (Z.div_mod k 18446744073709551616 ltac:(lia)) as Dk.
  pose proof (Z.mod_pos_bound v 18446744073709551616 ltac:(lia)) as Bv.
  pose proof (Z.mod_pos_bound k 18446744073709551616 ltac:(lia)) as Bk.
  set (qv := v / 18446744073709551616) in *. set (qk := k / 18446744073709551616) in *.
  set (rv := v mod 18446744073709551616) in *. set (rk := k mod 18446744073709551616) in *.
  clearbody qv qk rv rk. lia.
Qed.

(** gz_error's two runtime-call sites are allocation sites (free's return 0x88700, malloc's 0x88788). *)
Lemma ge_site_f : In 0x88ddc ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Lemma ge_site_m : In 0x88e44 ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Lemma ge_gzw_inj : forall v k, - 2 ^ 31 <= v < 2 ^ 31 -> - 2 ^ 31 <= k < 2 ^ 31 ->
  bv_unsigned (gzw v) = k mod 18446744073709551616 -> v = k.
Proof. intros v k Hv Hk E. rewrite gzw_wz, unsigned_lit_wrap in E. apply ge_mod64_inj; [exact Hv| exact Hk| exact E]. Qed.

Section GzErr.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Hypothesis Hpc : pc_of FGz_error = 0x88d4c.
Hypothesis Hcpc_f : cpc_of CFree = 0x58a6c.
Hypothesis Hcpc_m : cpc_of CMalloc = 0x58a70.
Hypothesis Hcpc_s : cpc_of CStrlen = 0x47384.
Hypothesis Hcpc_p : cpc_of CSnprintf = 0x473c8.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_f : 80 + cstack_of CFree <= stack_of FGz_error.
Hypothesis Hstk_m : 80 + cstack_of CMalloc <= stack_of FGz_error.
Hypothesis Hstk_s : 80 + cstack_of CStrlen <= stack_of FGz_error.
Hypothesis Hstk_p : cstack_of CSnprintf <= stack_of FGz_error.
Hypothesis Hstk_rt : 80 + RT_STACK <= stack_of FGz_error.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws bsegs addr env frame client.
(* B twin: the both image's UBSan arm checks the handle's alignment; every owned block is 16-aligned
. *)
Hypothesis Halign : law_owned_align addr env.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
Hypothesis Hcr_e : mcost 1 <= cr_of FGz_error.
Hypothesis Hlv_e : (1 <= lv_of FGz_error)%nat.
Hypothesis Hfree : free_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis Hmalloc : malloc_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis Hstrlen : strlen_cspecA addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis Hsnp : snprintf3_cspecA addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
(** gz_error's own rodata literals are addressable ("%s%s%s", ": "; ART's ACC_LITS rows, by [af_acc_lits]). *)
Hypothesis LITS : ro_litA RT 0x21240 7 /\ ro_litA RT 0x21260 3.

Local Notation env_A := (env_A addr env cl_live cl_frames RT).

(** The zero shadow byte of [a] in the state block, at the current memory after head stores since [m0]
    (PGzseekB's). *)
Local Ltac rdnow KART Hin a :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    lazymatch goal with MU : munch [(?L, ?H)] ?m0 mc, WM : wmono bsegs ?m0 mc |- _ =>
      let HA := fresh "HA" in let Hac := fresh "Hac" in
      pose proof (art_live_store RT AF _ m0 mc _ GZ_STATE_SIZE L H KART Hin ltac:(lia) ltac:(unfold GZ_STATE_SIZE; lia)
                    MU WM) as HA;
      pose proof (af_acc_live RT AF _ mc _ _ HA Hin) as (_ & Hac);
      unfold GZ_STATE_SIZE in Hac; rd Hac mc a; clear HA Hac
    end
  end.

(** ** The model, cut where the machine code meets its callees (GzP.GzLibP's) *)

(** The old message: freed (unless the old error was Z_MEM_ERROR) and forgotten. *)
Definition ge_head (g : G) : M St G :=
  match g_msg g with
  | Some (p, _) =>
      gbind gops (if negb (g_err g =? Z_MEM_ERROR) then gfree gops (Some p) else gret gops tt)
        (fun _ => gret gops (set_msg None g))
  | None => gret gops g
  end.

(** The rest, once x.have is settled. *)
Definition ge_k2 (err : Z) (msg : option (list Z)) (g2 : G) : M St G :=
  let g3 := set_err err g2 in
  match msg with
  | None => gret gops g3
  | Some m =>
      if err =? Z_MEM_ERROR then gret gops g3
      else
        let path := snd (g_path g3) in
        gbind gops (gmalloc gops (zlen path + zlen m + 3)) (fun p =>
        match p with
        | None => gret gops (set_err Z_MEM_ERROR g3)
        | Some q => gret gops (set_msg (Some (q, path ++ [58; 32] ++ m)) g3)
        end)
  end.

Definition ge_k (err : Z) (msg : option (list Z)) (g1 : G) : M St G := ge_k2 err msg g1.

Lemma gz_error_split : forall g err msg, gz_error gops g err msg = gbind gops (ge_head g) (ge_k err msg).
Proof using. reflexivity. Qed.

Lemma implMA_gbind : forall {A B : Type} (c0 : M St A) (k : A -> M St B) s Q cf,
  implMA bsegs node nstep obsF c0 s (fun a s' cf' => implMA bsegs node nstep obsF (k a) s' Q cf') cf ->
  implMA bsegs node nstep obsF (gbind gops c0 k) s Q cf.
Proof using Hnobs gbind_mbind.
  intros A B c0 k s Q cf H. rewrite gbind_mbind.
  exact (implMA_bind bsegs node nstep obsF obsF_sym' obsF_trans' Hnobs c0 k s _ Q cf H (fun a s' cf' H' => H')).
Qed.

Lemma implMA_gret : forall {A : Type} (a : A) s (Q : A -> St -> config -> Prop) cf, Q a s cf ->
  implMA bsegs node nstep obsF (gret gops a) s Q cf.
Proof using gret_mret.
  intros A a s Q cf H. rewrite gret_mret.
  exact (implMA_ret bsegs node nstep obsF (fun mo => conj eq_refl eq_refl) a s Q cf H).
Qed.

(** ** Inside gz_error's frame *)

(** The kept regions: the z_stream and the caller's [Orest]. *)
Definition ge_K (A : Z) (Orest : list (ptr * Z)) : list (Z * Z) :=
  (A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr Orest.

Local Notation FRC junk s7 s6 s5 s4 s3 s2 s1 s0 ra :=
  [CB 8 junk; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** The head with x.have [hv], the error [e] and the message pointer [w]. *)
Definition ge_hd (g : G) (hv e w : Z) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) :
    list cell :=
  gz_head hv nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp outp
          (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) e w (pad0_14 g pad0) pad1.

(** gz_error's world at memory [m1] and runtime state [Σ], what the gz layer owns being [O]: the caller's world
    (at the entry: [c], [s], [m], [Σ0]) framed below gz_error's frame, the kept regions unchanged, the runtime's
    invariant, and the live set's bookkeeping since the entry ([O0]). *)
Definition geI (A : Z) (Orest : list (ptr * Z)) (sp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 : rts RT)
    (O0 O : list (ptr * Z)) (Σ : rts RT) (st : St) (m1 : mem) : Prop :=
  env c st m1 O (wz (bv_unsigned sp + -80)) tp lo /\ frame c s st m m1 sp [] /\ keeps bsegs (ge_K A Orest) m m1
  /\ mem_inv bsegs m1 /\ ART RT Σ m1 /\ stk bsegs m1 lo (bv_unsigned sp + -80)
  /\ Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ)) O
  /\ incl (cl_live c) (rt_live RT Σ) /\ incl (cl_frames c) (rt_frames RT Σ)
  /\ (length (rt_live RT Σ) <= length (cl_live c) + length O)%nat
  /\ rt_frames RT Σ = rt_frames RT Σ0 /\ rt_sp0 RT Σ = rt_sp0 RT Σ0
  /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ) O0 O.

Lemma disj_K_head : forall A Orest, Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) ->
  disj_all [(A, A + 136)] (ge_K A Orest).
Proof using Hlv_e lv_of.
  intros A Orest H. unfold disj_all, ge_K. apply Forall_cons.
  - cbn [disjoint_from fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
  - refine (Forall_impl _ _ H). intros [a b] Hab. cbn [disjoint_from fst snd] in *. split; [lia| exact I].
Qed.

Lemma ge_K_sub : forall A Orest O, In (A, A + 248) (fp_of addr O) -> incl Orest O ->
  forall x, ~ outside (ge_K A Orest) x -> ~ outside (fp_of addr O) x.
Proof using Hlv_e lv_of.
  intros A Orest O Hin Hinc. apply not_outside_sub. unfold ge_K. apply Forall_cons.
  - exists (A, A + 248). split; [exact Hin| cbn; unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia].
  - apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
    unfold fp_of in *. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). apply in_map_iff. exists pn. split; [reflexivity| apply Hinc; exact Hpn].
Qed.

Lemma ge_sp80 : forall (sp : word), 80 <= bv_unsigned sp -> bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80.
Proof using Hlv_e lv_of.
  intros sp H. pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  apply unsigned_lit. lia.
Qed.

(** At the frame push. *)
Lemma geI_init : forall A Orest sp tp lo c s m (Σ : rts RT) O m1,
  env_A Σ c s m O sp tp lo -> In (A, A + 248) (fp_of addr O) -> incl Orest O ->
  munch [(bv_unsigned sp + -80, bv_unsigned sp)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> ART RT Σ m1 ->
  stk bsegs m1 lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  geI A Orest sp tp lo c s m Σ O O Σ s m1.
Proof using Hlv_e lv_of Hlaws client.
  intros A Orest sp tp lo c s m Σ O m1 [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] Hin Hinc MU WM Hmi HART Hst Hlo.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _).
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hss.
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m1).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m1 O sp (wz (bv_unsigned sp + -80)) tp lo Henv ltac:(rewrite ge_sp80 by lia; lia) MUo WM Hmi)
    as Henv1.
  destruct (Lown c s m m1 O sp tp lo Henv MUo WM Hmi) as [_ Hfr1].
  split; [exact Henv1|]. split; [exact Hfr1|].
  split.
  { apply (disj_all_keeps bsegs _ _ m m1 MU WM). unfold disj_all, ge_K. rewrite Forall_forall in Hss.
    apply Forall_cons.
    - pose proof (Hss _ Hin) as H. cbn [fst snd disjoint_from] in H |- *.
      unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
    - apply Forall_forall. intros [x y] Hxy.
      assert (Hxy' : In (x, y) (fp_of addr O)).
      { unfold fp_of in *. apply in_map_iff in Hxy. destruct Hxy as (pn & E & Hpn). apply in_map_iff. exists pn.
        split; [exact E| apply Hinc; exact Hpn]. }
      pose proof (Hss _ Hxy') as H. cbn [fst snd disjoint_from] in H |- *. split; [lia| exact I]. }
  split; [exact Hmi|]. split; [exact HART|]. split; [exact Hst|].
  split; [exact Hlive|]. split; [exact Hcl|]. split; [exact Hcf|]. split; [exact Hbd|].
  split; [reflexivity|]. split; [reflexivity| apply live_keep_refl].
Qed.

(** After stores into the state block's 128-byte head. *)
Lemma geI_write : forall A Orest sp tp lo c s m Σ0 O0 O Σ st m1 m2,
  geI A Orest sp tp lo c s m Σ0 O0 O Σ st m1 -> In (A, A + 248) (fp_of addr O) -> In (A, 248) (rt_live RT Σ) ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) -> A + 248 <= lo \/ bv_unsigned sp <= A ->
  munch [(A, A + 136)] m1 m2 -> wmono bsegs m1 m2 -> mem_inv bsegs m2 -> lo + 80 <= bv_unsigned sp ->
  geI A Orest sp tp lo c s m Σ0 O0 O Σ st m2.
Proof using Hlv_e lv_of AF Hlaws client.
  intros A Orest sp tp lo c s m Σ0 O0 O Σ st m1 m2 (He & Hf & Hk & Hmi1 & HART & Hst & Hl & Hcl & Hcf & Hbd & Efr & Esp
         & Hlk) Hin HinL HE3 HsA MU WM Hmi Hlo.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  pose proof (Lstk _ _ _ _ _ _ _ He) as (Hlo0 & _ & _).
  assert (MUw : munch ((lo, bv_unsigned (wz (bv_unsigned sp + -80))) :: fp_of addr O) m1 m2).
  { eapply munch_weaken; [| exact MU]. intros x [_ Hx]. pose proof (outside_mem _ _ _ x Hin Hx) as H.
    cbn [outside]. split; [lia| exact I]. }
  destruct (Lown c st m1 m2 O _ tp lo He MUw WM Hmi) as [He' Hf'].
  split; [exact He'|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hf (Lmono _ _ _ _ _ sp _ [] [] Hf' ltac:(rewrite ge_sp80 by lia; lia)
                                               (fun x H => H)))|].
  split; [eapply keeps_trans; [exact Hk|]; eapply disj_all_keeps; [exact MU| exact WM| exact (disj_K_head A Orest HE3)]|].
  split; [exact Hmi|].
  split; [exact (art_live_store RT AF Σ m1 m2 A 248 A (A + 136) HART HinL ltac:(lia) ltac:(lia) MU WM)|].
  split.
  { eapply (stk_transport_disjoint bsegs); [exact Hst| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I]. }
  split; [exact Hl|]. split; [exact Hcl|]. split; [exact Hcf|]. split; [exact Hbd|].
  split; [exact Efr|]. split; [exact Esp| exact Hlk].
Qed.

(** After a callee's return at gz_error's frame. *)
Lemma geI_call : forall A Orest sp tp lo c s m Σ0 O0 O O' (Σ Σ' : rts RT) st st' m1 m2 Kc,
  geI A Orest sp tp lo c s m Σ0 O0 O Σ st m1 ->
  env_A Σ' c st' m2 O' (wz (bv_unsigned sp + -80)) tp lo ->
  frame c st st' m1 m2 (wz (bv_unsigned sp + -80)) [] -> keeps bsegs Kc m1 m2 ->
  (forall x, ~ outside (ge_K A Orest) x -> ~ outside Kc x) ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -80) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O O' ->
  lo + 80 <= bv_unsigned sp ->
  geI A Orest sp tp lo c s m Σ0 O0 O' Σ' st' m2.
Proof using Hlv_e lv_of Hlaws client.
  intros A Orest sp tp lo c s m Σ0 O0 O O' Σ Σ' st st' m1 m2 Kc
         (He & Hf & Hk & Hmi1 & HART & Hst & Hl & Hcl & Hcf & Hbd & Efr & Esp & Hlk)
         [He' [_ [Hl' [Hcl' [Hcf' Hbd']]]]] Hf' Hk' Hs HART' Hmi' Hst' Efr' Esp' Hlk' Hlo.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  pose proof (Lstk _ _ _ _ _ _ _ He) as (Hlo0 & _ & _).
  split; [exact He'|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hf (Lmono _ _ _ _ _ sp _ [] [] Hf' ltac:(rewrite ge_sp80 by lia; lia)
                                               (fun x H => H)))|].
  split; [eapply keeps_trans; [exact Hk|]; eapply keeps_sub; [exact Hk'| exact Hs]|].
  split; [exact Hmi'|]. split; [exact HART'|]. split; [exact Hst'|].
  split; [exact Hl'|]. split; [exact Hcl'|]. split; [exact Hcf'|]. split; [exact Hbd'|].
  split; [rewrite Efr'; exact Efr|]. split; [rewrite Esp'; exact Esp|].
  exact (live_keep_trans _ _ _ _ _ _ _ Hlk Hlk').
Qed.

(** At free's entry (0x5878c, called from 0x886fc): the old message [p] in a0; the state block in s3, err in s6. *)
Definition ge_atF (g : G) (p : ptr) (err : Z) (w2 : word) (A : Z) (Orest : list (ptr * Z)) (sp gp tp : word) (lo : Z)
    (c : Cl) (s : St) (m : mem) (Σ : rts RT) (O0 : list (ptr * Z)) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 : list byte) (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (junk : list byte) (a3 a4 : word),
    ms = entry_st (wz 0x88ddc) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 w2 (wz (A + 120)) (wz (addr p)) (gzw err)
           (wz (addr p)) a3 a4 a5 a6 a7 (wz (A + 128)) (wz A) (wz 2147450880) (wz ((A + 128) ≫ 3 + 2147450880))
           (gzw err) s7o s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x58a6c m1
    /\ geI A Orest sp tp lo c s m Σ O0 O0 Σ s m1
    /\ rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)
    /\ rw_cells bsegs m1 A (ge_hd g (x_have (g_x g)) (g_err g) (addr p) nxt inp outp start skip how eof past rst pad0
                            pad1).

(** At 0x88714 (the old message gone: there was none, or it is freed and its pointer cleared), at runtime state
    [Σ] since the entry's [Σ0], what the gz layer owns being the state block and [Orest]. *)
Definition ge_at14 (g : G) (err : Z) (w2 : word) (A : Z) (Orest : list (ptr * Z)) (sp gp tp : word) (lo : Z)
    (c : Cl) (s : St) (m : mem) (Σ0 : rts RT) (O0 : list (ptr * Z)) (Σ : rts RT) (st : St)
    (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 : list byte) (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (junk : list byte)
                   (ra' t0 t1 t2 a2 a3 a4 a5 a6 a7 s3 s6 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 w2 (wz (A + 120)) (wz A) (gzw err) a2 a3 a4 a5 a6 a7
               (wz (A + 128)) s3 (wz 2147450880) (wz ((A + 128) ≫ 3 + 2147450880)) s6 s7o s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz 0x88df0) fc None m1 (seg_rom bsegs)
    /\ frm0 fc
    /\ geI A Orest sp tp lo c s m Σ0 O0 ((g_self g, GZ_STATE_SIZE) :: Orest) Σ st m1
    /\ rt_credit RT Σ0 <= rt_credit RT Σ /\ (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat
    /\ rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)
    /\ rw_cells bsegs m1 A (ge_hd g (x_have (g_x g)) (g_err g) 0 nxt inp outp start skip how eof past rst pad0 pad1).

(** From the entry with no old message: to 0x88714. *)
Lemma geA_w0n : forall (g : G) (err : Z) (A : Z) (Orest : list (ptr * Z))
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (w2 : word),
  A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  env_A Σ c s m ((g_self g, GZ_STATE_SIZE) :: Orest) sp tp lo ->
  rw_cells bsegs m A (ge_hd g (x_have (g_x g)) (g_err g) 0 nxt inp outp start skip how eof past rst pad0 pad1) ->
  lo <= bv_unsigned sp - stack_of FGz_error -> ART RT Σ m -> call_ok RT Σ m sp lo -> frm0 fc ->
  evt bsegs (ge_at14 g err w2 A Orest sp gp tp lo c s m Σ ((g_self g, GZ_STATE_SIZE) :: Orest) Σ s nxt inp outp start
               skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) (gzw err) w2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc 0x88d4c m).
Proof using Hlv_e lv_of AF Hlaws Halign client Hstk_rt.
  intros g err A Orest ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
         m c s lo Σ nxt inp outp start skip how eof past rst pad0 pad1 w2 EA HA0 HA1 Henv Hhead Hlo HART Hcall Hfc.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  assert (Hal : A mod 16 = 0) by (pose proof (Halign c s m _ sp tp lo Henv0) as Fal; cbn [fp_of map] in Fal;
    inversion Fal as [|? ? Hh _]; rewrite EA; exact Hh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hss. cbn [fp_of map fst snd] in Hss. apply Forall_cons_iff in Hss.
  destruct Hss as [HsA _]. cbn [fst snd] in HsA. rewrite <- EA in HsA. unfold GZ_STATE_SIZE in HsA.
  assert (Hin : In (A, GZ_STATE_SIZE) (rt_live RT Σ)) by (rewrite EA; inversion Hlive; assumption).
  pose proof (keep_intro _ Henv) as Kenv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hhead) as Khead. clear Hhead.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold entry_st.
  carve_frame 80%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 80 junk [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 10 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
  lazymatch goal with Hm : mem_inv bsegs m1 |- _ => rename Hm into Hmi1 end.
  unfold keep in Kenv, KART, Khead.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -80) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  assert (Hhead1 : rw_cells bsegs m1 A (ge_hd g (x_have (g_x g)) (g_err g) 0 nxt inp outp start skip how eof past rst
                                         pad0 pad1)).
  { eapply (rw_cells_transport bsegs _ m m1); [exact Khead| exact MU| exact WM|].
    cbn [cells_size csize Nat.add Z.of_nat disjoint_from ge_hd gz_head]. split; [lia| exact I]. }
  pose proof (geI_init A Orest sp tp lo c s m Σ _ m1 Kenv ltac:(left; rewrite EA; reflexivity)
                (fun x H => or_intror H) MU WM Hmi1 HART1 Hst ltac:(lia)) as HI.
  pose proof (af_client_consts RT AF Σ m1 HART1) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  pose proof (af_acc_live RT AF Σ m1 _ _ HART1 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART1 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m1 (A + 128). hb (A + 128).
  unfold ge_hd, gz_head in Hhead1.
  (* s0 := msg; the shadow base; the message field's check passes; the message field (none) *)
  (* B twin: B 0x88db4 beqz on the state (A <> 0); 0x88db8; 0x88dbc..0x88dc0 the UBSan alignment arm *)
  zstep. br KN. zstep. zstep. zstep. brf KA; try (exfalso; rewrite land7_mod in KA; clear - KA Hal; lia).
  do 8 zstep. first [if_lit | br K1].
  zstep. zstep. zstep. first [if_lit | br K2].
  apply evt_done. unfold ge_at14. do 20 eexists. split; [reflexivity|].
  split; [exact Hfc|]. split; [exact HI|]. split; [lia|]. split; [lia|].
  split; [exact FR| exact Hhead1].
Qed.

(** From the entry with an old message [p] (its error not Z_MEM_ERROR): to free's entry. *)
Lemma geA_w0s : forall (g : G) (p : ptr) (n err : Z) (A : Z) (Orest : list (ptr * Z))
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (w2 : word),
  A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 -> - 2 ^ 31 <= g_err g < 2 ^ 31 -> g_err g <> Z_MEM_ERROR ->
  env_A Σ c s m ((g_self g, GZ_STATE_SIZE) :: (p, n) :: Orest) sp tp lo ->
  rw_cells bsegs m A (ge_hd g (x_have (g_x g)) (g_err g) (addr p) nxt inp outp start skip how eof past rst pad0 pad1) ->
  0 < addr p < 2 ^ 63 -> lo <= bv_unsigned sp - stack_of FGz_error -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  evt bsegs (ge_atF g p err w2 A Orest sp gp tp lo c s m Σ ((g_self g, GZ_STATE_SIZE) :: (p, n) :: Orest) nxt inp outp
               start skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a5 a6 a7 t3 t4
               t5 t6 F fc)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) (gzw err) w2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc 0x88d4c m).
Proof using Hlv_e lv_of AF Hlaws Halign client Hstk_rt.
  intros g p n err A Orest ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
         m c s lo Σ nxt inp outp start skip how eof past rst pad0 pad1 w2 EA HA0 HA1 Herr0 Hge Henv Hhead Hp0' Hlo HART
         Hcall.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  assert (Hal : A mod 16 = 0) by (pose proof (Halign c s m _ sp tp lo Henv0) as Fal; cbn [fp_of map] in Fal;
    inversion Fal as [|? ? Hh _]; rewrite EA; exact Hh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hss. cbn [fp_of map fst snd] in Hss. apply Forall_cons_iff in Hss.
  destruct Hss as [HsA _]. cbn [fst snd] in HsA. rewrite <- EA in HsA. unfold GZ_STATE_SIZE in HsA.
  assert (Hin : In (A, GZ_STATE_SIZE) (rt_live RT Σ)) by (rewrite EA; inversion Hlive; assumption).
  pose proof (keep_intro _ Henv) as Kenv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hhead) as Khead. clear Hhead.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold entry_st.
  carve_frame 80%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 80 junk [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 10 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
  lazymatch goal with Hm : mem_inv bsegs m1 |- _ => rename Hm into Hmi1 end.
  unfold keep in Kenv, KART, Khead.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -80) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  assert (Hhead1 : rw_cells bsegs m1 A (ge_hd g (x_have (g_x g)) (g_err g) (addr p) nxt inp outp start skip how eof past
                                         rst pad0 pad1)).
  { eapply (rw_cells_transport bsegs _ m m1); [exact Khead| exact MU| exact WM|].
    cbn [cells_size csize Nat.add Z.of_nat disjoint_from ge_hd gz_head]. split; [lia| exact I]. }
  pose proof (geI_init A Orest sp tp lo c s m Σ _ m1 Kenv ltac:(left; rewrite EA; reflexivity)
                (fun x H => or_intror (or_intror H)) MU WM Hmi1 HART1 Hst ltac:(lia)) as HI.
  pose proof (af_client_consts RT AF Σ m1 HART1) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  pose proof (af_acc_live RT AF Σ m1 _ _ HART1 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART1 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m1 (A + 128). hb (A + 128). rd Hacc m1 (A + 120). hb (A + 120).
  unfold ge_hd, gz_head in Hhead1.
  (* s0 := msg; the shadow base; the message field's check passes; the message field (the old message) *)
  (* B twin: B 0x88db4 beqz on the state (A <> 0); 0x88db8; 0x88dbc..0x88dc0 the UBSan alignment arm *)
  zstep. br KN. zstep. zstep. zstep. brf KA; try (exfalso; rewrite land7_mod in KA; clear - KA Hal; lia).
  do 8 zstep. first [if_lit | br K1].
  zstep. zstep. zstep. br K2.
  (* err's check passes; err (not Z_MEM_ERROR) *)
  zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia. zstep. zstep. brf K4.
  { exfalso. apply Hge. apply (ge_mod64_inj (g_err g) Z_MEM_ERROR Herr0); [unfold Z_MEM_ERROR; lia| exact K4]. }
  (* s3 := the state block; a0 := the old message; s6 := err; jal free *)
  zstep. zstep. zstep. zstep.
  apply evt_done. unfold ge_atF. do 4 eexists. split; [reflexivity|].
  split; [exact HI|]. split; [exact FR| exact Hhead1].
Qed.

(** From free's return (0x88700): err and the state block back in a1 / a0; the message field's check passes; the
    field cleared; to 0x88714. *)
Lemma geA_wafree : forall (g : G) (p : ptr) (n err : Z) (A : Z) (Orest : list (ptr * Z)) (w2 : word)
    (sp gp tp : word) (lo : Z) (c : Cl) (s s' : St) (m m1 : mem) (Σ0 Σ1 : rts RT)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 junk : list byte)
    (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) ms,
  A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) -> A + 248 <= lo \/ bv_unsigned sp <= A ->
  lo + 80 <= bv_unsigned sp ->
  geI A Orest sp tp lo c s m Σ0 ((g_self g, GZ_STATE_SIZE) :: (p, n) :: Orest)
    ((g_self g, GZ_STATE_SIZE) :: (p, n) :: Orest) Σ0 s m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  rw_cells bsegs m1 A (ge_hd g (x_have (g_x g)) (g_err g) (addr p) nxt inp outp start skip how eof past rst pad0 pad1) ->
  rt_frames RT Σ1 = rt_frames RT Σ0 -> rt_credit RT Σ0 - 0 <= rt_credit RT Σ1 -> rt_sp0 RT Σ1 = rt_sp0 RT Σ0 ->
  (length (rt_live RT Σ1) <= length (rt_live RT Σ0) + 0)%nat ->
  live_keep addr (rt_live RT Σ0) (rt_live RT Σ1) ((g_self g, GZ_STATE_SIZE) :: (p, n) :: Orest)
    ((g_self g, GZ_STATE_SIZE) :: Orest) ->
  gz_post bsegs (env_A Σ1) frame (wz 0x88ddc) (wz (bv_unsigned sp + -80)) gp tp w2 (wz (A + 120)) (wz (A + 128)) (wz A)
    (wz 2147450880) (wz ((A + 128) ≫ 3 + 2147450880)) (gzw err) s7o s8 s9 s10 s11 c s m1 lo []
    (fp_of addr ([(g_self g, GZ_STATE_SIZE)] ++ Orest)) (fun _ => [(g_self g, GZ_STATE_SIZE)] ++ Orest)
    (fun _ _ _ _ => True) tt s' ms ->
  rt_after_f RT Σ1 (bv_unsigned (wz (bv_unsigned sp + -80))) lo m1 (ms_mem ms) ->
  evt bsegs (ge_at14 g err w2 A Orest sp gp tp lo c s m Σ0 ((g_self g, GZ_STATE_SIZE) :: (p, n) :: Orest) Σ1 s' nxt inp
               outp start skip how eof past rst pad0 pad1 rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11) ms.
Proof using Hlv_e lv_of AF Hlaws client.
  intros g p n err A Orest w2 sp gp tp lo c s s' m m1 Σ0 Σ1 nxt inp outp start skip how eof past rst pad0 pad1 junk
         rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms EA HA0 HA1 HE3 HsA Hlo HI FR Hhead Efr Ecr Esp Hlen Hlk
         Hpost Haft.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof HI as (HenvI & _). pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). clear HenvI.
  assert (Esp80 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply ge_sp80; lia).
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & _).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Esp80 in Hstk2.
  change (ART RT Σ1 m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
  change (stk bsegs m2 lo (bv_unsigned sp + -80)) in Hstk2.
  replace (ret_pc (wz 0x88ddc)) with (wz 0x88ddc) by (apply bv_eq; vm_compute; reflexivity).
  cbn [app] in Henv2, Hkp2.
  pose proof Henv2 as [_ [_ [Hlive2 _]]].
  pose proof (geI_call A Orest sp tp lo c s m Σ0 _ _ _ Σ0 Σ1 s s' m1 m2 _ HI Henv2 Hfr2 Hkp2
                (ge_K_sub A Orest ((g_self g, GZ_STATE_SIZE) :: Orest) ltac:(left; rewrite EA; reflexivity)
                   (fun x H => or_intror H))
                HART2 Hmi2 Hstk2 Efr Esp Hlk Hlo) as HI2.
  (* the frame and the head across free *)
  assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)).
  { apply (rw_cells_agree bsegs m1 m2 _ _ FR); intros x Hx; eapply Labove;
      [exact Hfr2| rewrite Esp80; lia| exact I]. }
  assert (Hhead2 : rw_cells bsegs m2 A (ge_hd g (x_have (g_x g)) (g_err g) (addr p) nxt inp outp start skip how eof past
                                         rst pad0 pad1)).
  { apply (rw_cells_agree bsegs m1 m2 A _ Hhead).
    replace (Z.of_nat (cells_size (ge_hd g (x_have (g_x g)) (g_err g) (addr p) nxt inp outp start skip how eof past rst
                                     pad0 pad1))) with 136
      by (cbn [cells_size csize ge_hd gz_head Nat.add]; reflexivity).
    eapply keeps_agree_iv; [exact Hkp2| left; rewrite EA; reflexivity| cbn; lia| cbn; unfold GZ_STATE_SIZE; lia]. }
  clear FR Hhead Hfr2 Hkp2 Henv2.
  assert (Hin : In (A, GZ_STATE_SIZE) (rt_live RT Σ1)) by (rewrite EA; inversion Hlive2; assumption).
  pose proof (af_acc_live RT AF Σ1 m2 _ _ HART2 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ1 m2 _ _ HART2 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m2 (A + 128). hb (A + 128).
  unfold ge_hd, gz_head in Hhead2.
  pose proof (keep_intro _ HI2) as KI2. clear HI2.
  pose proof (munch_refl [(A, A + 136)] m2) as MUh. pose proof (wmono_refl bsegs m2) as WMh.
  (* a1 := err; a0 := the state block; the message field's check passes; msg := NULL *)
  zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zs0.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m3 end.
  lazymatch goal with Hm : mem_inv bsegs m3, MU : munch _ m2 m3, WM : wmono bsegs m2 m3 |- _ =>
    rename MU into MUh3; rename WM into WMh3; rename Hm into Hmi3
  end.
  unfold keep in KI2.
  pose proof (geI_write A Orest sp tp lo c s m Σ0 _ _ Σ1 s' m2 m3 KI2 ltac:(left; rewrite EA; reflexivity) Hin HE3 HsA
                MUh3 WMh3 Hmi3 Hlo) as HI3.
  assert (FR3 : rw_cells bsegs m3 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)).
  { first [ exact FR2
          | eapply (rw_cells_transport bsegs _ m2 m3); [exact FR2| exact MUh3| exact WMh3|];
            cbn [cells_size csize Nat.add Z.of_nat disjoint_from]; split; [lia| exact I] ]. }
  apply evt_done. unfold ge_at14. do 20 eexists. split; [reflexivity|].
  split; [exact Hfc2|]. split; [exact HI3|]. split; [lia|]. split; [lia|].
  split; [exact FR3|]. unfold ge_hd. exact Hhead2.
Qed.

(** ** gz_error's post *)

(** The result relation (the statement's, with the state block at [A]). *)
Definition ge_R (g : G) (err : Z) (msg : option (list Z)) (A : Z) (Orest : list (ptr * Z))
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) : G -> St -> mem -> word -> Prop :=
  fun g' _ m' _ =>
    err_result g err g' /\ msg_ok g' /\ (msg = None -> g_msg g' = None)
    /\ rw_cells bsegs m' A (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1)
    /\ forall p bs, g_msg g' = Some (p, bs) ->
         u8arr bsegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
         /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
                   ((A, A + GZ_STATE_SIZE) :: fp_of addr Orest).

Definition ge_post (g : G) (err : Z) (msg : option (list Z)) (A : Z) (Orest : list (ptr * Z))
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte)
    (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    (r : G) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo []
               (ge_K A Orest) (fun g' => (g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest)
               (ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1) r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

Lemma ge_er_k : forall (g : G) err hv e' mg, (hv = 0 \/ hv = x_have (g_x g)) -> (e' = err \/ e' = Z_MEM_ERROR) ->
  err_result g err (set_msg mg (set_err e' (set_have hv (set_msg None g)))).
Proof using. intros g err hv e' mg Hh He. exists hv, e', mg. split; [reflexivity| split; [exact He| exact Hh]]. Qed.

Lemma ge_set_have_same : forall g : G, set_msg None g = set_have (x_have (g_x g)) (set_msg None g).
Proof using. intros g. destruct g as [self x]. destruct x. reflexivity. Qed.

(** The result relation for a handle left with no message. *)
Lemma ge_R_nomsg : forall (g : G) err msg hv e' A Orest nxt inp outp start skip how eof past rst pad0 pad1 st m' a0,
  (hv = 0 \/ hv = x_have (g_x g)) -> (e' = err \/ e' = Z_MEM_ERROR) ->
  rw_cells bsegs m' A (ge_hd g hv e' 0 nxt inp outp start skip how eof past rst pad0 pad1) ->
  ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 (set_err e' (set_have hv (set_msg None g)))
    st m' a0.
Proof using.
  intros g err msg hv e' A Orest nxt inp outp start skip how eof past rst pad0 pad1 st m' a0 Hh He Hc.
  split; [exact (ge_er_k g err hv e' None Hh He)|].
  split; [intros _; reflexivity|]. split; [intros _; reflexivity|].
  split; [exact Hc|].
  intros p bs E. discriminate E.
Qed.

(** The epilogue at 0x8881c: the saved registers back, the frame popped, the return. *)
Lemma geA_exit : forall (g g' : G) (err : Z) (msg : option (list Z)) (A : Z) (Orest O0 : list (ptr * Z))
    (Σ0 Σ : rts RT) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 junk : list byte)
    (rao sp gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) (c : Cl) (s st : St) (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m O0 sp tp lo -> tp = wz TP_A ->
  geI A Orest sp tp lo c s m Σ0 O0 ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest) Σ st m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 g' st m1 a0 ->
  frm0 fc -> lo + 80 <= bv_unsigned sp ->
  evt bsegs (ge_post g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ rao sp gp tp s0o s1o s2o s3o
               s4o s5o s6o s7o s8 s9 s10 s11 c s m lo g' st)
    (MS (mkR ra (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 s8 s9 s10
             s11 t3 t4 t5 t6)
        F (wz 0x88ed8) fc None m1 (seg_rom bsegs)).
Proof using Hlv_e lv_of Hlaws client.
  intros g g' err msg A Orest O0 Σ0 Σ nxt inp outp start skip how eof past rst pad0 pad1 junk rao sp gp tp s0o s1o s2o
         s3o s4o s5o s6o s7o s8 s9 s10 s11 c s st m m1 lo ra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7
         t3 t4 t5 t6 F fc Henv0 Htp (Henv1 & Hfr1 & Hk1 & Hmi1 & HART1 & Hstk1 & Hlive1 & Hcl1 & Hcf1 & Hbd1 & _ & _ & _)
         FR HR Hfc Hlo.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as (Hlo0 & _ & _).
  assert (Hs80 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply ge_sp80; lia).
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 80) with 80 in Hsfr. replace (bv_unsigned sp + -80 + 80) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv1) as Kenv1. clear Henv1.
  pose proof (keep_intro _ HART1) as KART. clear HART1.
  pose proof (keep_intro _ Hstk1) as Kstk. clear Hstk1.
  do 11 zstep.
  unfold keep in Ksfr, KR, Kenv1, KART, Kstk.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c st m1 _ sp _ tp lo s m _ Kenv1 Henv0); [rewrite Hs80; lia| rewrite Hs80; exact Ksfr]
                   | split; [exact Htp| split; [exact Hlive1| split; [exact Hcl1| split; [exact Hcf1| exact Hbd1]]]]]|].
    split; [exact Hfr1|]. split; [exact Hk1| exact KR].
  - split; [exact KART|]. split; [exact Hmi1|].
    apply (stk_merge bsegs m1 lo (bv_unsigned sp + -80) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** The handle after the head's two stores: x.have cleared for a fatal error, the error stored. *)
Definition ge_g2 (err : Z) (g : G) : G :=
  set_err err (set_msg None g).

(** From 0x88714 with no new message to write (msg = NULL, or Z_MEM_ERROR): x.have cleared for a fatal error, the
    error stored (each behind its shadow check), the epilogue. *)
Lemma geA_t14x : forall (g : G) (err : Z) (msg : option (list Z)) (w2 : word) (A : Z) (Orest O0 : list (ptr * Z))
    (sp gp tp : word) (lo : Z) (c : Cl) (s st : St) (m : mem) (Σ0 Σ : rts RT)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte)
    (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) ms,
  - 2 ^ 31 <= err < 2 ^ 31 -> A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) -> A + 248 <= lo \/ bv_unsigned sp <= A ->
  lo + 80 <= bv_unsigned sp -> env c s m O0 sp tp lo -> tp = wz TP_A ->
  (msg = None /\ w2 = wz 0) \/ err = Z_MEM_ERROR ->
  ge_at14 g err w2 A Orest sp gp tp lo c s m Σ0 O0 Σ st nxt inp outp start skip how eof past rst pad0 pad1 rao s0o s1o
    s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms ->
  evt bsegs (ge_post g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ rao sp gp tp s0o s1o s2o s3o
               s4o s5o s6o s7o s8 s9 s10 s11 c s m lo (ge_g2 err g) st) ms.
Proof using Hlv_e lv_of AF Hlaws client.
  intros g err msg w2 A Orest O0 sp gp tp lo c s st m Σ0 Σ nxt inp outp start skip how eof past rst pad0 pad1 rao s0o
         s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms Herr EA HA0 HA1 HE3 HsA Hlo Henv0 Htp Hex
         (m1 & junk & ra' & t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & s3 & s6 & t3 & t4 & t5 & t6 & F & fc & -> &
          Hfc & HI & Hcr & Hlen & FR & Hhead).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as (Hlo0 & _ & _).
  pose proof HI as (_ & _ & _ & Hmi1 & HART1 & _ & Hlive1 & _).
  assert (Hin : In (A, GZ_STATE_SIZE) (rt_live RT Σ)) by (rewrite EA; inversion Hlive1; assumption).
  pose proof (af_acc_live RT AF Σ m1 _ _ HART1 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART1 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m1 (A + 120). hb (A + 120). rd Hacc m1 A. hb A.
  unfold ge_hd, gz_head in Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Henv0) as Kenv0. clear Henv0.
  pose proof (munch_refl [(A, A + 136)] m1) as MUh. pose proof (wmono_refl bsegs m1) as WMh.
  (* 1.4: no x.have store; straight to the shadow check of err *)
  pose (hv0 := x_have (g_x g)).
  assert (Eg2 : ge_g2 err g = set_err err (set_have hv0 (set_msg None g)))
    by (unfold ge_g2, hv0; rewrite <- ge_set_have_same; reflexivity).
  assert (Hhv : hv0 = 0 \/ hv0 = x_have (g_x g)) by (right; reflexivity).
  (* the three ways at 0x88734: err's check passes; li a2,-4; err := err; Z_MEM_ERROR?  msg NULL? *)
  all: zstep; zstep; zstep; zstep; first [if_lit | br K6].
  all: zstep; zs0.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
         lazymatch goal with Hm : mem_inv bsegs mm, MU : munch [(_, _)] ?mA mm, WM : wmono bsegs ?mA mm |- _ =>
           rename MU into MUh2; rename WM into WMh2; rename Hm into Hmi2; rename mm into m2
         end
       end.
  all: unfold keep in KI, Kenv0.
  all: pose proof (geI_write A Orest sp tp lo c s m Σ0 _ _ Σ st m1 m2 KI ltac:(left; rewrite EA; reflexivity) Hin HE3
                     HsA MUh2 WMh2 Hmi2 Hlo) as HI2.
  all: assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao))
         by (first [ exact FR
                   | eapply (rw_cells_transport bsegs _ m1 m2); [exact FR| exact MUh2| exact WMh2|];
                     cbn [cells_size csize Nat.add Z.of_nat disjoint_from]; split; [lia| exact I] ]).
  all: zstep; brf K3.
  all: try (zstep; brf K4).
  (* every way left ends at the epilogue, or is impossible *)
  all: lazymatch goal with
       | |- evt _ _ (MS _ _ (wz 560856) _ _ _ _) => idtac
       | _ => exfalso
       end.
  (* on to gz_error's message: neither Z_MEM_ERROR nor msg = NULL, against the premise *)
  all: lazymatch goal with
       | |- False =>
           destruct Hex as [[_ Ew2] | Em];
           [ subst w2; apply K4; first [reflexivity | vm_compute; reflexivity]
           | rewrite Em in K3; apply K3; first [reflexivity | vm_compute; reflexivity] ]
       | _ => idtac
       end.
  (* the epilogue *)
  all: rewrite gzw_wz in Hhead.
  all: rewrite Eg2.
  all: eapply (geA_exit g (set_err err (set_have hv0 (set_msg None g))) err msg A Orest O0 Σ0 Σ);
         [ exact Kenv0 | exact Htp | exact HI2 | exact FR2 | | exact Hfc | exact Hlo ].
  all: apply ge_R_nomsg; [exact Hhv | left; reflexivity | unfold ge_hd; exact Hhead].
Qed.

(** At the first strlen's entry (0x470a4, called from 0x8876c): the path in a0; x.have [hv] and the error stored. *)
Definition ge_atS1 (g : G) (hv err M : Z) (A : Z) (Orest O0 : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl)
    (s : St) (m : mem) (Σ0 Σ : rts RT) (st : St) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte)
    (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (junk : list byte) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
                   (fc : bv 32),
    ms = entry_st (wz 0x88e2c) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz M) (wz (A + 120))
           (wz (addr (fst (g_path g)))) (gzw err) a2 a3 a4 a5 a6 a7 (wz (A + 128)) (wz (A + 32)) (wz 2147450880)
           (wz ((A + 128) ≫ 3 + 2147450880)) (wz ((A + 120) ≫ 3 + 2147450880)) (wz ((A + 32) ≫ 3 + 2147450880))
           s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x47384 m1
    /\ frm0 fc
    /\ geI A Orest sp tp lo c s m Σ0 O0 ((g_self g, GZ_STATE_SIZE) :: Orest) Σ st m1
    /\ rt_credit RT Σ0 <= rt_credit RT Σ /\ (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat
    /\ rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)
    /\ rw_cells bsegs m1 A (ge_hd g hv err 0 nxt inp outp start skip how eof past rst pad0 pad1).

(** From 0x88714 with a message to write (not Z_MEM_ERROR, msg at [M]): x.have cleared for a fatal error, the error
    stored, the path's field read behind its check; to the first strlen. *)
Lemma geA_t14s : forall (g : G) (err M : Z) (A : Z) (Orest O0 : list (ptr * Z))
    (sp gp tp : word) (lo : Z) (c : Cl) (s st : St) (m : mem) (Σ0 Σ : rts RT)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte)
    (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) ms,
  - 2 ^ 31 <= err < 2 ^ 31 -> err <> Z_MEM_ERROR -> 0 < M < 2 ^ 64 -> A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) -> A + 248 <= lo \/ bv_unsigned sp <= A ->
  lo + 80 <= bv_unsigned sp ->
  ge_at14 g err (wz M) A Orest sp gp tp lo c s m Σ0 O0 Σ st nxt inp outp start skip how eof past rst pad0 pad1 rao s0o
    s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms ->
  evt bsegs (fun ms' => exists hv, (hv = 0 \/ hv = x_have (g_x g))
                         /\ ge_g2 err g = set_err err (set_have hv (set_msg None g))
                         /\ ge_atS1 g hv err M A Orest O0 sp gp tp lo c s m Σ0 Σ st nxt inp outp start skip how eof past
                              rst pad0 pad1 rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms') ms.
Proof using Hlv_e lv_of AF Hlaws client.
  intros g err M A Orest O0 sp gp tp lo c s st m Σ0 Σ nxt inp outp start skip how eof past rst pad0 pad1 rao s0o
         s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms Herr Hne HM EA HA0 HA1 HE3 HsA Hlo
         (m1 & junk & ra' & t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & s3 & s6 & t3 & t4 & t5 & t6 & F & fc & -> &
          Hfc & HI & Hcr & Hlen & FR & Hhead).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof HI as (HenvI & _ & _ & Hmi1 & HART1 & _ & Hlive1 & _).
  pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). clear HenvI.
  assert (Hin : In (A, GZ_STATE_SIZE) (rt_live RT Σ)) by (rewrite EA; inversion Hlive1; assumption).
  pose proof (af_acc_live RT AF Σ m1 _ _ HART1 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART1 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m1 (A + 120). hb (A + 120). rd Hacc m1 A. hb A. hb (A + 32).
  unfold ge_hd, gz_head in Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (munch_refl [(A, A + 136)] m1) as MUh. pose proof (wmono_refl bsegs m1) as WMh.
  (* 1.4: no x.have store *)
  pose (hv0 := x_have (g_x g)).
  assert (Eg2 : ge_g2 err g = set_err err (set_have hv0 (set_msg None g)))
    by (unfold ge_g2, hv0; rewrite <- ge_set_have_same; reflexivity).
  assert (Hhv : hv0 = 0 \/ hv0 = x_have (g_x g)) by (right; reflexivity).
  (* the three ways at 0x88734: err's check passes; li a2,-4; err := err *)
  all: zstep; zstep; zstep; zstep; first [if_lit | br K6].
  all: zstep; zs0.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
         lazymatch goal with Hm : mem_inv bsegs mm, MU : munch [(_, _)] ?mA mm, WM : wmono bsegs ?mA mm |- _ =>
           rename MU into MUh2; rename WM into WMh2; rename Hm into Hmi2; rename mm into m2
         end
       end.
  all: unfold keep in KI.
  all: pose proof (geI_write A Orest sp tp lo c s m Σ0 _ _ Σ st m1 m2 KI ltac:(left; rewrite EA; reflexivity) Hin HE3
                     HsA MUh2 WMh2 Hmi2 Hlo) as HI2.
  all: assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao))
         by (first [ exact FR
                   | eapply (rw_cells_transport bsegs _ m1 m2); [exact FR| exact MUh2| exact WMh2|];
                     cbn [cells_size csize Nat.add Z.of_nat disjoint_from]; split; [lia| exact I] ]).
  (* Z_MEM_ERROR?  msg NULL?  neither, against the premises *)
  all: zstep; brf K3.
  all: try (exfalso; apply Hne; apply (ge_gzw_inj err Z_MEM_ERROR Herr); [unfold Z_MEM_ERROR; lia| exact K3]).
  all: zstep; brf K4.
  all: try (exfalso; lia).
  (* the path's field: its check passes; the path; jal strlen *)
  all: rdnow HART1 Hin (A + 32).
  all: zstep; zstep; zstep; zstep; zstep; first [if_lit | br K7].
  all: zstep; zstep.
  all: rewrite gzw_wz in Hhead.
  all: apply evt_done; exists hv0; split; [exact Hhv|]; split; [exact Eg2|].
  all: unfold ge_atS1; do 17 eexists; split; [reflexivity|].
  all: split; [exact Hfc|]; split; [exact HI2|]; split; [lia|]; split; [lia|].
  all: split; [exact FR2| unfold ge_hd; exact Hhead].
Qed.

(** ** Across a callee that keeps what the gz layer owns *)

(** gz_error's world, its frame and its head at a callee's return, from the callee's post. *)
Lemma ge_ret : forall A Orest sp tp lo c s m Σ0 O0 O (Σ Σ' : rts RT) st st' m1 m2 junk
    (rao s0o s1o s2o s3o s4o s5o s6o s7o : word) (hd : list cell),
  geI A Orest sp tp lo c s m Σ0 O0 O Σ st m1 -> In (A, A + 248) (fp_of addr O) -> incl Orest O ->
  rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  rw_cells bsegs m1 A hd -> cells_size hd = 136%nat ->
  env_A Σ' c st' m2 O (wz (bv_unsigned sp + -80)) tp lo -> frame c st st' m1 m2 (wz (bv_unsigned sp + -80)) [] ->
  keeps bsegs (fp_of addr O) m1 m2 -> ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -80) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O O ->
  lo + 80 <= bv_unsigned sp ->
  geI A Orest sp tp lo c s m Σ0 O0 O Σ' st' m2
  /\ rw_cells bsegs m2 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)
  /\ rw_cells bsegs m2 A hd.
Proof using Hlv_e lv_of Hlaws client.
  intros A Orest sp tp lo c s m Σ0 O0 O Σ Σ' st st' m1 m2 junk rao s0o s1o s2o s3o s4o s5o s6o s7o hd HI Hin Hinc FR Hhd
         Hsz He Hf Hk HART Hmi Hst Efr Esp Hlk Hlo.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof HI as (HenvI & _). pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). clear HenvI.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply ge_sp80; lia).
  split; [exact (geI_call A Orest sp tp lo c s m Σ0 O0 O O Σ Σ' st st' m1 m2 _ HI He Hf Hk
                   (ge_K_sub A Orest O Hin Hinc) HART Hmi Hst Efr Esp Hlk Hlo)|].
  split.
  - apply (rw_cells_agree bsegs m1 m2 _ _ FR); intros x Hx; eapply Labove; [exact Hf| rewrite Es; lia| exact I].
  - apply (rw_cells_agree bsegs m1 m2 A hd Hhd). rewrite Hsz. change (Z.of_nat 136) with 136.
    eapply keeps_agree_iv; [exact Hk| exact Hin| lia| lia].
Qed.

(** The path (in [Orest]) at a later memory, when the kept regions are unchanged (GzP.GzLibP's [path_carry]). *)
Lemma ge_path_carry : forall A Orest m m1 (pp : ptr) path, keeps bsegs (ge_K A Orest) m m1 ->
  In (pp, zlen path + 1) Orest -> GzContracts.cstr bsegs m (addr pp) path -> GzContracts.cstr bsegs m1 (addr pp) path.
Proof using Hlv_e lv_of.
  intros A Orest m m1 pp path Hk Hin [Hb Hf]. split; [|exact Hf].
  apply (bytes_at_agree bsegs m m1 _ _ Hb).
  eapply keeps_agree_iv; [exact Hk| right; exact (in_fp addr Orest _ Hin)| cbn; lia|].
  cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia.
Qed.

(** A read-only string at any memory (GzP.GzLibP's [ro_cstr_carry]). *)
Lemma ge_ro_cstr_carry : forall m m' P bs, GzContracts.cstr bsegs m P bs -> ro_bytes bsegs P (gz_bytes (bs ++ [0])) ->
  mem_inv bsegs m' -> GzContracts.cstr bsegs m' P bs.
Proof using.
  intros m m' P bs [Hb Hf] Hro Hmi. split; [|exact Hf]. destruct Hb as (H0 & Hl & _).
  apply ro_bytes_at; assumption.
Qed.

(** At a callee's entry [pcc] from gz_error's frame (return address [rac]) on the message's path: msg in s0, s1 [s1v],
    a0 [a0v], s2 [s2v], s4 [s4v]; s3 the path's field, s5..s7 the shadow addresses of the msg / err / path fields;
    the message field [w]; what the gz layer owns [O]; the budget so far [Bud]. *)
Definition ge_atX (rac pcc : Z) (s1v a0v s2v s4v : word) (g : G) (hv err M w : Z) (A : Z)
    (Orest O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 Σ : rts RT) (st : St)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte)
    (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) (Bud : Prop) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (junk : list byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
                   (fc : bv 32),
    ms = entry_st (wz rac) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz M) s1v a0v a1 a2 a3 a4 a5 a6 a7 s2v
           (wz (A + 32)) s4v (wz ((A + 128) ≫ 3 + 2147450880)) (wz ((A + 120) ≫ 3 + 2147450880))
           (wz ((A + 32) ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6 F fc pcc m1
    /\ frm0 fc
    /\ geI A Orest sp tp lo c s m Σ0 O0 O Σ st m1
    /\ Bud
    /\ rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)
    /\ rw_cells bsegs m1 A (ge_hd g hv err w nxt inp outp start skip how eof past rst pad0 pad1).

Lemma ge_hd_size : forall g hv err w nxt inp outp start skip how eof past rst pad0 pad1,
  cells_size (ge_hd g hv err w nxt inp outp start skip how eof past rst pad0 pad1) = 136%nat.
Proof using. reflexivity. Qed.

(** From the first strlen's return (0x88770): s4 := strlen(path); a0 := msg; jal strlen. *)
Lemma geA_aS1 : forall (g : G) (hv err M L1 : Z) (A : Z) (Orest O0 : list (ptr * Z)) (sp gp tp : word) (lo : Z)
    (c : Cl) (s st st' : St) (m m1 : mem) (Σ0 Σ Σ' : rts RT) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 junk : list byte) (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) ms,
  A = addr (g_self g) -> lo + 80 <= bv_unsigned sp ->
  geI A Orest sp tp lo c s m Σ0 O0 ((g_self g, GZ_STATE_SIZE) :: Orest) Σ st m1 ->
  rt_credit RT Σ0 <= rt_credit RT Σ -> (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat ->
  rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  rw_cells bsegs m1 A (ge_hd g hv err 0 nxt inp outp start skip how eof past rst pad0 pad1) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_credit RT Σ - 0 <= rt_credit RT Σ' -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + 0)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ') ((g_self g, GZ_STATE_SIZE) :: Orest) ((g_self g, GZ_STATE_SIZE) :: Orest) ->
  gz_post bsegs (env_A Σ') frame (wz 0x88e2c) (wz (bv_unsigned sp + -80)) gp tp (wz M) (wz (A + 120)) (wz (A + 128))
    (wz (A + 32)) (wz 2147450880) (wz ((A + 128) ≫ 3 + 2147450880)) (wz ((A + 120) ≫ 3 + 2147450880))
    (wz ((A + 32) ≫ 3 + 2147450880)) s8 s9 s10 s11 c st m1 lo [] (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest))
    (fun _ => (g_self g, GZ_STATE_SIZE) :: Orest) (fun r _ _ a0' => a0' = wz r) L1 st' ms ->
  rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -80))) lo m1 (ms_mem ms) ->
  evt bsegs (ge_atX 0x88e38 0x47384 (wz (A + 120)) (wz M) (wz (A + 128)) (wz L1) g hv err M 0 A Orest O0
               ((g_self g, GZ_STATE_SIZE) :: Orest) sp gp tp lo c s m Σ0 Σ' st' nxt inp outp start skip how eof past
               rst pad0 pad1 rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11
               (rt_credit RT Σ0 <= rt_credit RT Σ' /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0))%nat)) ms.
Proof using Hlv_e lv_of Hlaws client.
  intros g hv err M L1 A Orest O0 sp gp tp lo c s st st' m m1 Σ0 Σ Σ' nxt inp outp start skip how eof past rst pad0 pad1
         junk rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms EA Hlo HI Hcr Hlen FR Hhead Efr Ecr Esp Hlen' Hlk
         Hpost Haft.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80).
  { pose proof HI as (HenvI & _). pose proof Hlaws as (Lmi & Lstk & _).
    pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). apply ge_sp80; lia. }
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & Hb0).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Es in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
  change (stk bsegs m2 lo (bv_unsigned sp + -80)) in Hstk2.
  subst b0.
  replace (ret_pc (wz 0x88e2c)) with (wz 0x88e2c) by (apply bv_eq; vm_compute; reflexivity).
  destruct (ge_ret A Orest sp tp lo c s m Σ0 O0 _ Σ Σ' st st' m1 m2 junk rao s0o s1o s2o s3o s4o s5o s6o s7o _ HI
              ltac:(left; rewrite EA; reflexivity) (fun x H => or_intror H) FR Hhead (ge_hd_size _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
              Henv2 Hfr2 Hkp2 HART2 Hmi2 Hstk2 Efr Esp Hlk Hlo) as (HI2 & FR2 & Hhead2).
  (* s4 := the path's length; a0 := msg; jal strlen *)
  zstep. zstep. zstep.
  apply evt_done. unfold ge_atX. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc2|]. split; [exact HI2|]. split; [split; lia|]. split; [exact FR2| exact Hhead2].
Qed.

(** From the second strlen's return (0x8877c): a0 := strlen(path) + strlen(msg) + 3; jal malloc. *)
Lemma geA_aS2 : forall (g : G) (hv err M L1 L2 : Z) (A : Z) (Orest O0 : list (ptr * Z)) (sp gp tp : word) (lo : Z)
    (c : Cl) (s st st' : St) (m m1 : mem) (Σ0 Σ Σ' : rts RT) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 junk : list byte) (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) ms,
  A = addr (g_self g) -> lo + 80 <= bv_unsigned sp -> 0 <= L1 < 2 ^ 32 -> 0 <= L2 < 2 ^ 32 ->
  geI A Orest sp tp lo c s m Σ0 O0 ((g_self g, GZ_STATE_SIZE) :: Orest) Σ st m1 ->
  rt_credit RT Σ0 <= rt_credit RT Σ -> (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat ->
  rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  rw_cells bsegs m1 A (ge_hd g hv err 0 nxt inp outp start skip how eof past rst pad0 pad1) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_credit RT Σ - 0 <= rt_credit RT Σ' -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + 0)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ') ((g_self g, GZ_STATE_SIZE) :: Orest) ((g_self g, GZ_STATE_SIZE) :: Orest) ->
  gz_post bsegs (env_A Σ') frame (wz 0x88e38) (wz (bv_unsigned sp + -80)) gp tp (wz M) (wz (A + 120)) (wz (A + 128))
    (wz (A + 32)) (wz L1) (wz ((A + 128) ≫ 3 + 2147450880)) (wz ((A + 120) ≫ 3 + 2147450880))
    (wz ((A + 32) ≫ 3 + 2147450880)) s8 s9 s10 s11 c st m1 lo [] (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest))
    (fun _ => (g_self g, GZ_STATE_SIZE) :: Orest) (fun r _ _ a0' => a0' = wz r) L2 st' ms ->
  rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -80))) lo m1 (ms_mem ms) ->
  evt bsegs (ge_atX 0x88e44 0x58a70 (wz (A + 120)) (wz (L1 + L2 + 3)) (wz (A + 128)) (wz L1) g hv err M 0 A Orest O0
               ((g_self g, GZ_STATE_SIZE) :: Orest) sp gp tp lo c s m Σ0 Σ' st' nxt inp outp start skip how eof past
               rst pad0 pad1 rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11
               (rt_credit RT Σ0 <= rt_credit RT Σ' /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0))%nat)) ms.
Proof using Hlv_e lv_of Hlaws client.
  intros g hv err M L1 L2 A Orest O0 sp gp tp lo c s st st' m m1 Σ0 Σ Σ' nxt inp outp start skip how eof past rst pad0
         pad1 junk rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms EA Hlo HL1 HL2 HI Hcr Hlen FR Hhead Efr Ecr Esp
         Hlen' Hlk Hpost Haft.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80).
  { pose proof HI as (HenvI & _). pose proof Hlaws as (Lmi & Lstk & _).
    pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). apply ge_sp80; lia. }
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & Hb0).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Es in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
  change (stk bsegs m2 lo (bv_unsigned sp + -80)) in Hstk2.
  subst b0.
  replace (ret_pc (wz 0x88e38)) with (wz 0x88e38) by (apply bv_eq; vm_compute; reflexivity).
  destruct (ge_ret A Orest sp tp lo c s m Σ0 O0 _ Σ Σ' st st' m1 m2 junk rao s0o s1o s2o s3o s4o s5o s6o s7o _ HI
              ltac:(left; rewrite EA; reflexivity) (fun x H => or_intror H) FR Hhead (ge_hd_size _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
              Henv2 Hfr2 Hkp2 HART2 Hmi2 Hstk2 Efr Esp Hlk Hlo) as (HI2 & FR2 & Hhead2).
  (* a0 := L1 + L2 + 3; jal malloc *)
  zstep. zstep. zstep.
  apply evt_done. unfold ge_atX. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc2|]. split; [exact HI2|]. split; [split; lia|]. split; [exact FR2| exact Hhead2].
Qed.

(** From malloc's return (0x88788): the message field's check passes; msg := the new block [q]; the path's field's
    check passes; s1 := the path; jal strlen. *)
Lemma geA_aM : forall (g : G) (hv err M L1 n : Z) (r : option ptr) (A : Z) (Orest O0 : list (ptr * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s st st' : St) (m m1 : mem) (Σ0 Σ Σ' : rts RT) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 junk : list byte) (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) ms,
  A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) -> A + 248 <= lo \/ bv_unsigned sp <= A ->
  lo + 80 <= bv_unsigned sp -> 0 < n ->
  geI A Orest sp tp lo c s m Σ0 O0 ((g_self g, GZ_STATE_SIZE) :: Orest) Σ st m1 ->
  rt_credit RT Σ0 <= rt_credit RT Σ -> (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat ->
  rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  rw_cells bsegs m1 A (ge_hd g hv err 0 nxt inp outp start skip how eof past rst pad0 pad1) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_credit RT Σ - mcost n <= rt_credit RT Σ' -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + 1)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ') ((g_self g, GZ_STATE_SIZE) :: Orest)
    (match r with Some p => (p, n) :: (g_self g, GZ_STATE_SIZE) :: Orest | None => (g_self g, GZ_STATE_SIZE) :: Orest end) ->
  gz_post bsegs (env_A Σ') frame (wz 0x88e44) (wz (bv_unsigned sp + -80)) gp tp (wz M) (wz (A + 120)) (wz (A + 128))
    (wz (A + 32)) (wz L1) (wz ((A + 128) ≫ 3 + 2147450880)) (wz ((A + 120) ≫ 3 + 2147450880))
    (wz ((A + 32) ≫ 3 + 2147450880)) s8 s9 s10 s11 c st m1 lo [] (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest))
    (fun r => match r with Some p => (p, n) :: (g_self g, GZ_STATE_SIZE) :: Orest
                         | None => (g_self g, GZ_STATE_SIZE) :: Orest end)
    (fun r _ m' a0' =>
       exists p, r = Some p /\ a0' = wz (addr p) /\ 0 < addr p /\ addr p + n < 2 ^ 63 /\ wr_at bsegs m' (addr p) n
       /\ (exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at bsegs m' (addr p) bs)
       /\ Forall (fun iv => addr p + n <= fst iv \/ snd iv <= addr p) (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest)))
    r st' ms ->
  rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -80))) lo m1 (ms_mem ms) ->
  evt bsegs (fun ms' => exists q : ptr, r = Some q /\ 0 < addr q /\ addr q + n < 2 ^ 63
               /\ (exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at bsegs (ms_mem ms') (addr q) bs)
               /\ Forall (fun iv => addr q + n <= fst iv \/ snd iv <= addr q)
                         (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest))
               /\ ge_atX 0x88e6c 0x47384 (wz (addr (fst (g_path g)))) (wz (addr (fst (g_path g)))) (wz (A + 128))
                    (wz (addr q)) g hv err M (addr q) A Orest O0 ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) sp gp tp
                    lo c s m Σ0 Σ' st' nxt inp outp start skip how eof past rst pad0 pad1 rao s0o s1o s2o s3o s4o s5o s6o
                    s7o s8 s9 s10 s11
                    (rt_credit RT Σ0 - mcost n <= rt_credit RT Σ'
                     /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0) + 1)%nat) ms') ms.
Proof using Hlv_e lv_of AF Hlaws client.
  intros g hv err M L1 n r A Orest O0 sp gp tp lo c s st st' m m1 Σ0 Σ Σ' nxt inp outp start skip how eof past rst pad0
         pad1 junk rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms EA HA0 HA1 HE3 HsA Hlo Hn0 HI Hcr Hlen FR Hhead
         Efr Ecr Esp Hlen' Hlk Hpost Haft.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof HI as (HenvI & _). pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). clear HenvI.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply ge_sp80; lia).
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
  destruct HR as (q & -> & -> & Hq0 & Hq1 & Hwr & Hbs & Hqsep).
  assert (Hqb : 0 <= addr q < 2 ^ 64) by lia.
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Es in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
  change (stk bsegs m2 lo (bv_unsigned sp + -80)) in Hstk2.
  replace (ret_pc (wz 0x88e44)) with (wz 0x88e44) by (apply bv_eq; vm_compute; reflexivity).
  pose proof (geI_call A Orest sp tp lo c s m Σ0 O0 _ _ Σ Σ' st st' m1 m2 _ HI Henv2 Hfr2 Hkp2
                (ge_K_sub A Orest ((g_self g, GZ_STATE_SIZE) :: Orest) ltac:(left; rewrite EA; reflexivity)
                   (fun x H => or_intror H))
                HART2 Hmi2 Hstk2 Efr Esp Hlk Hlo) as HI2.
  assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)).
  { apply (rw_cells_agree bsegs m1 m2 _ _ FR); intros x Hx; eapply Labove; [exact Hfr2| rewrite Es; lia| exact I]. }
  assert (Hhead2 : rw_cells bsegs m2 A (ge_hd g hv err 0 nxt inp outp start skip how eof past rst pad0 pad1)).
  { apply (rw_cells_agree bsegs m1 m2 A _ Hhead). rewrite ge_hd_size. change (Z.of_nat 136) with 136.
    eapply keeps_agree_iv; [exact Hkp2| left; rewrite EA; reflexivity| cbn; lia| cbn; unfold GZ_STATE_SIZE; lia]. }
  pose proof Henv2 as [_ [_ [Hlive2 _]]].
  assert (Hin : In (A, GZ_STATE_SIZE) (rt_live RT Σ')).
  { rewrite EA. inversion Hlive2 as [|? ? _ Hl2]. inversion Hl2. assumption. }
  pose proof (af_acc_live RT AF Σ' m2 _ _ HART2 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ' m2 _ _ HART2 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m2 (A + 128). hb (A + 128). hb (A + 32).
  unfold ge_hd, gz_head in Hhead2.
  pose proof (keep_intro _ HI2) as KI2. clear HI2.
  pose proof (keep_intro _ Hbs) as KBs. clear Hbs.
  pose proof (munch_refl [(A, A + 136)] m2) as MUh. pose proof (wmono_refl bsegs m2) as WMh.
  (* the message field's check passes; s4 := q; msg := q; q is not NULL *)
  zstep. zstep. first [if_lit | br K1].
  zstep. zs0.
  zstep. br K2.
  (* the path's field: its check passes; s1 := the path; a0 := s1; jal strlen *)
  rdnow HART2 Hin (A + 32).
  zstep. zstep. first [if_lit | br K3].
  zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with Hm : mem_inv bsegs mm, MU : munch [(_, _)] ?mA mm, WM : wmono bsegs ?mA mm |- _ =>
      rename MU into MUh3; rename WM into WMh3; rename Hm into Hmi3; rename mm into m3
    end
  end.
  unfold keep in KI2, KBs.
  pose proof (geI_write A Orest sp tp lo c s m Σ0 _ _ Σ' st' m2 m3 KI2 ltac:(right; left; rewrite EA; reflexivity) Hin
                HE3 HsA MUh3 WMh3 Hmi3 Hlo) as HI3.
  assert (FR3 : rw_cells bsegs m3 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)).
  { first [ exact FR2
          | eapply (rw_cells_transport bsegs _ m2 m3); [exact FR2| exact MUh3| exact WMh3|];
            cbn [cells_size csize Nat.add Z.of_nat disjoint_from]; split; [lia| exact I] ]. }
  apply evt_done. exists q. split; [reflexivity|]. split; [exact Hq0|]. split; [exact Hq1|].
  split.
  { destruct KBs as (bsq & Hlq & Hbq). exists bsq. split; [exact Hlq|]. cbn [ms_mem].
    eapply bytes_at_transport; [exact Hbq| exact MUh3|].
    cbn [disjoint_from]. split; [| exact I].
    rewrite Forall_forall in Hqsep. pose proof (Hqsep (A, A + 248) ltac:(left; rewrite EA; reflexivity)) as H.
    cbn [fst snd] in H. lia. }
  split; [exact Hqsep|].
  unfold ge_atX. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc2|]. split; [exact HI3|]. split; [split; lia|]. split; [exact FR3| unfold ge_hd; exact Hhead2].
Qed.

(** From the third strlen's return (0x887b0): s2 := strlen(path); a0 := msg; jal strlen. *)
Lemma geA_aS3 : forall (g : G) (hv err M L1 n : Z) (q : ptr) (A : Z) (Orest O0 : list (ptr * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s st st' : St) (m m1 : mem) (Σ0 Σ Σ' : rts RT) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 junk : list byte) (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) (Bud : Prop) ms,
  A = addr (g_self g) -> lo + 80 <= bv_unsigned sp ->
  geI A Orest sp tp lo c s m Σ0 O0 ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) Σ st m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  rw_cells bsegs m1 A (ge_hd g hv err (addr q) nxt inp outp start skip how eof past rst pad0 pad1) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ') ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)
    ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) ->
  gz_post bsegs (env_A Σ') frame (wz 0x88e6c) (wz (bv_unsigned sp + -80)) gp tp (wz M) (wz (addr (fst (g_path g))))
    (wz (A + 128)) (wz (A + 32)) (wz (addr q)) (wz ((A + 128) ≫ 3 + 2147450880)) (wz ((A + 120) ≫ 3 + 2147450880))
    (wz ((A + 32) ≫ 3 + 2147450880)) s8 s9 s10 s11 c st m1 lo []
    (fp_of addr ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest))
    (fun _ => (q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) (fun r _ _ a0' => a0' = wz r) L1 st' ms ->
  rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -80))) lo m1 (ms_mem ms) ->
  Bud ->
  evt bsegs (ge_atX 0x88e78 0x47384 (wz (addr (fst (g_path g)))) (wz M) (wz L1) (wz (addr q)) g hv err M (addr q) A
               Orest O0 ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) sp gp tp lo c s m Σ0 Σ' st' nxt inp outp start
               skip how eof past rst pad0 pad1 rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 Bud) ms.
Proof using Hlv_e lv_of Hlaws client.
  intros g hv err M L1 n q A Orest O0 sp gp tp lo c s st st' m m1 Σ0 Σ Σ' nxt inp outp start skip how eof past rst pad0
         pad1 junk rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 Bud ms EA Hlo HI FR Hhead Efr Esp Hlk Hpost Haft
         HBud.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80).
  { pose proof HI as (HenvI & _). pose proof Hlaws as (Lmi & Lstk & _).
    pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). apply ge_sp80; lia. }
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & Hb0).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Es in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
  change (stk bsegs m2 lo (bv_unsigned sp + -80)) in Hstk2.
  subst b0.
  replace (ret_pc (wz 0x88e6c)) with (wz 0x88e6c) by (apply bv_eq; vm_compute; reflexivity).
  destruct (ge_ret A Orest sp tp lo c s m Σ0 O0 _ Σ Σ' st st' m1 m2 junk rao s0o s1o s2o s3o s4o s5o s6o s7o _ HI
              ltac:(right; left; rewrite EA; reflexivity) (fun x H => or_intror (or_intror H)) FR Hhead
              (ge_hd_size _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Henv2 Hfr2 Hkp2 HART2 Hmi2 Hstk2 Efr Esp Hlk Hlo)
    as (HI2 & FR2 & Hhead2).
  (* s2 := the path's length; a0 := msg; jal strlen *)
  zstep. zstep. zstep.
  apply evt_done. unfold ge_atX. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc2|]. split; [exact HI2|]. split; [exact HBud|]. split; [exact FR2| exact Hhead2].
Qed.

(** At snprintf's entry (0x470e8), tail-called at the caller's stack pointer with the caller's ra and s0..s7:
    snprintf(q, L, "%s%s%s", path, ": ", msg). *)
Definition ge_atP (g : G) (hv err M L : Z) (q : ptr) (n : Z) (A : Z) (Orest O0 : list (ptr * Z)) (ra sp gp tp : word)
    (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 Σ : rts RT) (st : St) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 : list byte) (s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) (Bud : Prop) :
    machine_state -> Prop :=
  fun ms => exists (m1 : mem) (t0 t1 t2 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = entry_st ra sp gp tp t0 t1 t2 s0o s1o (wz (addr q)) (wz L) (wz 0x21240) (wz (addr (fst (g_path g))))
           (wz 0x21260) (wz M) a6 a7 s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x473c8 m1
    /\ frm0 fc
    /\ env_A Σ c st m1 ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) sp tp lo
    /\ frame c s st m m1 sp [] /\ keeps bsegs (ge_K A Orest) m m1
    /\ mem_inv bsegs m1 /\ ART RT Σ m1 /\ stk bsegs m1 lo (bv_unsigned sp)
    /\ rt_frames RT Σ = rt_frames RT Σ0 /\ rt_sp0 RT Σ = rt_sp0 RT Σ0
    /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ) O0 ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)
    /\ Bud
    /\ rw_cells bsegs m1 A (ge_hd g hv err (addr q) nxt inp outp start skip how eof past rst pad0 pad1).

(** From the fourth strlen's return (0x887bc): snprintf's arguments, the saved registers back, the frame popped, the
    tail call. *)
Lemma geA_aS4 : forall (g : G) (hv err M L1 L2 n : Z) (q : ptr) (A : Z) (Orest O0 : list (ptr * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s st st' : St) (m m1 : mem) (Σ0 Σ Σ' : rts RT) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 junk : list byte) (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) (Bud : Prop) ms,
  A = addr (g_self g) -> lo + 80 <= bv_unsigned sp -> env c s m O0 sp tp lo -> 0 <= L1 < 2 ^ 32 -> 0 <= L2 < 2 ^ 32 ->
  geI A Orest sp tp lo c s m Σ0 O0 ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) Σ st m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  rw_cells bsegs m1 A (ge_hd g hv err (addr q) nxt inp outp start skip how eof past rst pad0 pad1) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ') ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)
    ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) ->
  gz_post bsegs (env_A Σ') frame (wz 0x88e78) (wz (bv_unsigned sp + -80)) gp tp (wz M) (wz (addr (fst (g_path g))))
    (wz L1) (wz (A + 32)) (wz (addr q)) (wz ((A + 128) ≫ 3 + 2147450880)) (wz ((A + 120) ≫ 3 + 2147450880))
    (wz ((A + 32) ≫ 3 + 2147450880)) s8 s9 s10 s11 c st m1 lo []
    (fp_of addr ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest))
    (fun _ => (q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) (fun r _ _ a0' => a0' = wz r) L2 st' ms ->
  rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -80))) lo m1 (ms_mem ms) ->
  Bud ->
  evt bsegs (ge_atP g hv err M (L1 + L2 + 3) q n A Orest O0 rao sp gp tp lo c s m Σ0 Σ' st' nxt inp outp start skip how
               eof past rst pad0 pad1 s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 Bud) ms.
Proof using Hlv_e lv_of Hlaws client.
  intros g hv err M L1 L2 n q A Orest O0 sp gp tp lo c s st st' m m1 Σ0 Σ Σ' nxt inp outp start skip how eof past rst
         pad0 pad1 junk rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 Bud ms EA Hlo Henv0 HL1 HL2 HI FR Hhead Efr
         Esp Hlk Hpost Haft HBud.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as (Hlo0 & _ & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply ge_sp80; lia).
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & Hb0).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Es in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
  change (stk bsegs m2 lo (bv_unsigned sp + -80)) in Hstk2.
  subst b0.
  pose proof Henv2 as [_ [Htp_ge _]].
  replace (ret_pc (wz 0x88e78)) with (wz 0x88e78) by (apply bv_eq; vm_compute; reflexivity).
  destruct (ge_ret A Orest sp tp lo c s m Σ0 O0 _ Σ Σ' st st' m1 m2 junk rao s0o s1o s2o s3o s4o s5o s6o s7o _ HI
              ltac:(right; left; rewrite EA; reflexivity) (fun x H => or_intror (or_intror H)) FR Hhead
              (ge_hd_size _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Henv2 Hfr2 Hkp2 HART2 Hmi2 Hstk2 Efr Esp Hlk Hlo)
    as (HI2 & FR2 & Hhead2).
  destruct HI2 as (Henv3 & Hfr3 & Hk3 & Hmi3 & HART3 & Hstk3 & Hlive3 & Hcl3 & Hcf3 & Hbd3 & Efr3 & Esp3 & Hlk3).
  pose proof (stk_of_rw_cells bsegs _ _ _ FR2) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 80) with 80 in Hsfr. replace (bv_unsigned sp + -80 + 80) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ Henv3) as Kenv3. clear Henv3.
  pose proof (keep_intro _ Henv0) as Kenv0. clear Henv0.
  pose proof (keep_intro _ HART3) as KART3. clear HART3.
  pose proof (keep_intro _ Hstk3) as Kstk3. clear Hstk3.
  pose proof (keep_intro _ Hhead2) as Khead. clear Hhead2.
  (* snprintf's arguments; the saved registers back; the frame popped; j snprintf *)
  do 20 zstep.
  unfold keep in Ksfr, Kenv3, Kenv0, KART3, Kstk3, Khead.
  apply evt_done. unfold ge_atP. do 12 eexists. split; [reflexivity|].
  split; [exact Hfc2|].
  split; [split; [eapply (Lpop c st' m2 _ sp _ tp lo s m _ Kenv3 Kenv0); [rewrite Es; lia| rewrite Es; exact Ksfr]
                 | split; [exact Htp_ge| split; [exact Hlive3| split; [exact Hcl3| split; [exact Hcf3| exact Hbd3]]]]]|].
  split; [exact Hfr3|]. split; [exact Hk3|]. split; [exact Hmi3|]. split; [exact KART3|].
  split; [apply (stk_merge bsegs m2 lo (bv_unsigned sp + -80) (bv_unsigned sp)); [exact Kstk3| exact Ksfr| lia]|].
  split; [exact Efr3|]. split; [exact Esp3|].
  split; [exact Hlk3|]. split; [exact HBud| exact Khead].
Qed.

(** snprintf's post (it returned to gz_error's caller) is gz_error's, for the new message "path: msg". *)
Lemma geA_fin : forall (g : G) (hv err : Z) (bs : list Z) (q : ptr) (n : Z) (A : Z) (Orest : list (ptr * Z))
    (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st st' : St) (m m1 : mem)
    (lo : Z) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (len : Z) ms',
  A = addr (g_self g) -> (hv = 0 \/ hv = x_have (g_x g)) -> err <> Z_MEM_ERROR ->
  n = zlen (snd (g_path g)) + zlen bs + 3 -> 0 < addr q -> addr q + n < 2 ^ 63 ->
  Forall (fun iv => addr q + n <= fst iv \/ snd iv <= addr q) (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest)) ->
  frame c s st m m1 sp [] -> keeps bsegs (ge_K A Orest) m m1 ->
  rw_cells bsegs m1 A (ge_hd g hv err (addr q) nxt inp outp start skip how eof past rst pad0 pad1) ->
  gz_post bsegs (env_A Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c st m1 lo []
    (fp_of addr ([] ++ (g_self g, GZ_STATE_SIZE) :: Orest)) (fun _ => [] ++ (q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)
    (fun r _ m' a0' => a0' = wz r /\ u8arr bsegs m' (addr q) (gz_bytes (snd (g_path g) ++ [58; 32] ++ bs ++ [0])))
    len st' ms' ->
  rt_after_f RT Σ' (bv_unsigned sp) lo m1 (ms_mem ms') ->
  ge_post g err (Some bs) A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 c s m lo
    (set_msg (Some (q, snd (g_path g) ++ [58; 32] ++ bs)) (set_err err (set_have hv (set_msg None g)))) st' ms'.
Proof using Hlv_e lv_of Hlaws client.
  intros g hv err bs q n A Orest Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st st' m m1 lo nxt inp outp
         start skip how eof past rst pad0 pad1 len ms' EA Hhv Hne En Hq0 Hq1 Hqsep Hfr1 Hk1 Hhead Hpost Haft.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  destruct Hpost as (x0 & x1 & x2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & x3 & x4 & x5 & x6 & F' & fc' & m' &
                     -> & Hfc' & [Henv' [Htp' [Hlive' [Hcl' [Hcf' Hbd']]]]] & Hfr' & Hkp' & Hy0 & Hu8).
  cbn [app] in Henv', Hlive', Hbd', Hkp'.
  assert (Ezl : zlen (snd (g_path g) ++ [58; 32] ++ bs) + 1 = n)
    by (rewrite En; unfold zlen; rewrite !length_app; cbn [length]; lia).
  assert (Hperm : Permutation ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)
                    ((g_self g, GZ_STATE_SIZE) :: (q, n) :: Orest)) by apply perm_swap.
  split; [| exact Haft].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc'|].
  split.
  { cbn [g_self set_msg set_err set_have set_x msg_allocs g_msg app]. rewrite Ezl.
    split; [eapply Lperm; [exact Hperm| exact Henv']|].
    split; [exact Htp'|].
    split; [exact (Permutation_Forall Hperm Hlive')|].
    split; [exact Hcl'|]. split; [exact Hcf'|].
    rewrite <- (Permutation_length Hperm). exact Hbd'. }
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 Hfr')|].
  split.
  { eapply keeps_trans; [exact Hk1|]. eapply keeps_sub; [exact Hkp'|].
    apply ge_K_sub; [left; rewrite EA; reflexivity| intros x Hx; right; exact Hx]. }
  assert (Hhead' : rw_cells bsegs m' A (ge_hd g hv err (addr q) nxt inp outp start skip how eof past rst pad0 pad1)).
  { apply (rw_cells_agree bsegs m1 m' A _ Hhead). rewrite ge_hd_size. change (Z.of_nat 136) with 136.
    eapply keeps_agree_iv; [exact Hkp'| left; rewrite EA; reflexivity| cbn; lia| cbn; unfold GZ_STATE_SIZE; lia]. }
  unfold ge_R.
  split; [exact (ge_er_k g err hv err (Some (q, snd (g_path g) ++ [58; 32] ++ bs)) Hhv (or_introl eq_refl))|].
  split; [intros E; exfalso; exact (Hne E)|]. split; [intros E; discriminate E|].
  split.
  { unfold head_cells, gz_head, msg_addr. cbn [g_msg set_msg set_err set_have set_x g_x x_have x_pos g_mode g_fd g_path
      g_size g_want g_direct g_level g_strategy g_seek g_err]. exact Hhead'. }
  intros p0 bs0 E. cbn [g_msg set_msg] in E. injection E as Ep Eb. subst p0 bs0.
  split; [rewrite <- !app_assoc; exact Hu8|].
  split; [exact Hq0|].
  assert (Ezl2 : zlen (snd (g_path g) ++ 58 :: 32 :: bs) + 1 = n) by exact Ezl.
  split; [lia|].
  cbn [fp_of map fst snd] in Hqsep. rewrite <- EA in Hqsep. unfold GZ_STATE_SIZE in *.
  first [ replace (addr q + zlen (snd (g_path g) ++ 58 :: 32 :: bs) + 1) with (addr q + n) by lia
        | replace (addr q + zlen (snd (g_path g) ++ [58; 32] ++ bs) + 1) with (addr q + n) by lia ].
  exact Hqsep.
Qed.

(** ** The model after the old message *)

Lemma ge_k_ret_eq : forall err msg (g : G), (msg = None \/ err = Z_MEM_ERROR) ->
  ge_k err msg (set_msg None g) = gret gops (ge_g2 err g).
Proof using.
  intros err msg g H. unfold ge_k, ge_k2, ge_g2. destruct msg as [bs|].
  - destruct H as [H|H]; [discriminate H| subst err]. reflexivity.
  - reflexivity.
Qed.

Lemma ge_k_some_eq : forall err bs (g : G) hv, err <> Z_MEM_ERROR ->
  ge_g2 err g = set_err err (set_have hv (set_msg None g)) ->
  ge_k err (Some bs) (set_msg None g)
  = gbind gops (gmalloc gops (zlen (snd (g_path g)) + zlen bs + 3)) (fun p =>
      match p with
      | None => gret gops (set_err Z_MEM_ERROR (set_err err (set_have hv (set_msg None g))))
      | Some q => gret gops (set_msg (Some (q, snd (g_path g) ++ [58; 32] ++ bs)) (set_err err (set_have hv (set_msg None g))))
      end).
Proof using.
  intros err bs g hv Hne E. unfold ge_k, ge_k2. cbv zeta.
  replace (err =? Z_MEM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact Hne). cbv iota.
  change (set_err err (set_msg None g)) with (ge_g2 err g).
  rewrite E. reflexivity.
Qed.

Lemma ge_mcost : forall n, 0 < n <= 64512 -> mcost n = mcost 1.
Proof using Hlv_e lv_of. intros n Hn. unfold mcost. replace (n <=? 64512) with true by (symmetry; apply Z.leb_le; lia). reflexivity. Qed.

(** gz_error's post, as [call_contract_A] states it, with the budget since the entry's [Σ0]. *)
Definition ge_Q (g : G) (err : Z) (msg : option (list Z)) (A : Z) (Orest : list (ptr * Z))
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Σ0 : rts RT) (O0 : list (ptr * Z))
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z) :
    G -> St -> config -> Prop :=
  fun r s' cf' => exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (ge_post g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7
         s8 s9 s10 s11 c s m lo r s') cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ0 /\ rt_credit RT Σ0 - cr_of FGz_error <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ0 /\ rt_vsh RT Σ' = rt_vsh RT Σ0
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0) + lv_of FGz_error)%nat
    /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ') O0 ((g_self r, GZ_STATE_SIZE) :: msg_allocs r ++ Orest).

Lemma ge_g2_owned : forall err (g : G) Orest,
  (g_self (ge_g2 err g), GZ_STATE_SIZE) :: msg_allocs (ge_g2 err g) ++ Orest = (g_self g, GZ_STATE_SIZE) :: Orest.
Proof using. intros err g Orest. unfold ge_g2. reflexivity. Qed.

Lemma ge_mcost1 : mcost 1 = 134217728.
Proof using. reflexivity. Qed.

(** The path (an owned live block) as strlen's and snprintf's interceptors check it, at any runtime state. *)
Lemma ge_path_facts : forall (Σ : rts RT) (m1 : mem) (g : G) (O Orest : list (ptr * Z)),
  ART RT Σ m1 -> Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ)) O -> incl Orest O ->
  In (fst (g_path g), zlen (snd (g_path g)) + 1) Orest ->
  str_slackA m1 (addr (fst (g_path g))) (snd (g_path g))
  /\ acc bsegs m1 (addr (fst (g_path g))) (zlen (snd (g_path g)) + 1)
  /\ rng_class RT Σ (addr (fst (g_path g))) (zlen (snd (g_path g)) + 1).
Proof using Hlv_e lv_of AF.
  intros Σ m1 g O Orest HART Hlive Hinc Hpin.
  rewrite Forall_forall in Hlive. pose proof (Hlive _ (Hinc _ Hpin)) as Hl. cbn [fst snd] in Hl.
  destruct (af_live_slack RT AF Σ m1 _ _ HART Hl) as (slack & Hb & H8 & _).
  pose proof (af_acc_live RT AF Σ m1 _ _ HART Hl) as (_ & Hacc).
  split; [exists slack; split; [replace (addr (fst (g_path g)) + zlen (snd (g_path g)) + 1)
                                   with (addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) by lia; exact Hb|];
          replace (- (addr (fst (g_path g)) + zlen (snd (g_path g)) + 1))
            with (- (addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))) by lia; exact H8|].
  split; [exact Hacc|].
  left. exists (addr (fst (g_path g))), (zlen (snd (g_path g)) + 1). split; [exact Hl| lia].
Qed.

(** A literal message (in rodata, addressable) as the interceptors check it, at any runtime state. *)
Lemma ge_msg_facts : forall (Σ : rts RT) (m1 : mem) (M : Z) (bs : list Z) (sl : list byte),
  ART RT Σ m1 -> mem_inv bsegs m1 -> ro_litA RT M (zlen bs + 1) ->
  ro_bytes bsegs (M + zlen bs + 1) sl -> (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl) ->
  M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64 ->
  str_slackA m1 M bs /\ acc bsegs m1 M (zlen bs + 1) /\ rng_class RT Σ M (zlen bs + 1).
Proof using Hlv_e lv_of.
  intros Σ m1 M bs sl HART Hmi (HM0 & HM1 & Hacc) Hro H8 Hb.
  assert (Hbl : 0 <= zlen bs) by (unfold zlen; lia).
  split; [exists sl; split; [apply ro_bytes_at; [exact Hmi| lia| lia| exact Hro]| exact H8]|].
  split; [exact (Hacc Σ m1 HART)|].
  right. right. right. split; lia.
Qed.

(** From 0x88714 (the old message gone) to gz_error's post. *)
Lemma ge_tailA : forall (g : G) (err : Z) (msg : option (list Z)) (M : Z) (A : Z) (Orest O0 : list (ptr * Z))
    (Σ0 Σ : rts RT) (st : St) (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (w2 : word),
  - 2 ^ 31 <= err < 2 ^ 31 -> A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  zlen (snd (g_path g)) < 32 -> In (fst (g_path g), zlen (snd (g_path g)) + 1) Orest -> (length Orest <= 9)%nat ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) -> A + 248 <= lo \/ bv_unsigned sp <= A ->
  env c s m O0 sp tp lo -> tp = wz TP_A ->
  lo <= bv_unsigned sp - stack_of FGz_error -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGz_error <= FRAMES_MAX)%nat -> cr_of FGz_error <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGz_error) <= LIVE_MAX ->
  GzContracts.cstr bsegs m (addr (fst (g_path g))) (snd (g_path g)) ->
  match msg with
  | None => w2 = wz 0
  | Some bs => GzContracts.cstr bsegs m M bs /\ ro_bytes bsegs M (gz_bytes (bs ++ [0])) /\ zlen bs <= 46
               /\ w2 = wz M /\ 0x10000 <= M /\ M + zlen bs + 1 <= SEGTOP_A
               /\ (err <> Z_MEM_ERROR -> ro_litA RT M (zlen bs + 1))
               /\ (err <> Z_MEM_ERROR ->
                    exists sl, ro_bytes bsegs (M + zlen bs + 1) sl
                               /\ (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
                               /\ M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64)
  end ->
  rt_frames RT Σ = rt_frames RT Σ0 -> rt_credit RT Σ0 <= rt_credit RT Σ -> rt_sp0 RT Σ = rt_sp0 RT Σ0 ->
  rt_vsh RT Σ = rt_vsh RT Σ0 ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat ->
  live_keep addr (rt_live RT Σ0) (rt_live RT Σ) O0 ((g_self g, GZ_STATE_SIZE) :: Orest) ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ (WalkB.pin PMc mo0)
    (ge_at14 g err w2 A Orest sp gp tp lo c s m Σ0 O0 Σ st nxt inp outp start skip how eof past rst pad0 pad1 ra s0 s1
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf ->
  implMA bsegs node nstep obsF (ge_k err msg (set_msg None g)) st
    (ge_Q g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ0 O0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7
       s8 s9 s10 s11 c s m lo) cf.
Proof using LITS Hsnp Hstrlen Hmalloc Hlv_e Hcr_e Hnobs AF Hlaws client Hstk_rt Hstk_p Hstk_s Hstk_m Hcstk Hcpc_p Hcpc_s Hcpc_m cstack_of cpc_of gbind_mbind gret_mret.
  intros g err msg M A Orest O0 Σ0 Σ st PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo
         nxt inp outp start skip how eof past rst pad0 pad1 w2 Herr EA HA0 HA1 Hplen Hpin Horl HE3 HsA Henv0 Htp Hlo Hsp
         Hcall Hceil Hfk Hcr Hlvr Hpath Hmsg Bfr Bcr Bsp Bvs Blen Blk Hms Hfd HA.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo80 : lo + 80 <= bv_unsigned sp) by lia.
  assert (Esp80 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply ge_sp80; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -80)) mod 16 = 0).
  { rewrite Esp80. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  pose proof (Hcstk CStrlen) as HcS. pose proof (Hcstk CMalloc) as HcM. pose proof (Hcstk CSnprintf) as HcP.
  pose proof ge_mcost1 as Emc1.
  (* a way with no new message: the post at Σ *)
  assert (Hpure : (msg = None /\ w2 = wz 0) \/ err = Z_MEM_ERROR ->
                  implMA bsegs node nstep obsF (gret gops (ge_g2 err g)) st
                    (ge_Q g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ0 O0 ra sp gp tp s0 s1
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf).
  { intros Hex. rewrite gret_mret.
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc mo0 _
             (ge_post g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ ra sp gp tp s0 s1 s2 s3 s4
                s5 s6 s7 s8 s9 s10 s11 c s m lo (ge_g2 err g) st) cf Hms HA).
    - intros ms H14. exact (geA_t14x g err msg w2 A Orest O0 sp gp tp lo c s st m Σ0 Σ nxt inp outp start skip how eof
                              past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms Herr EA HA0 HA1 HE3 HsA Hlo80
                              Henv0 Htp Hex H14).
    - intros c' H. destruct (asta_unpin RT Σ PMc mo0 _ c' H) as [HA' _].
      unfold ge_Q. exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')|].
      split; [exact Bfr|]. split; [lia|]. split; [exact Bsp|]. split; [exact Bvs|]. split; [lia|].
      rewrite ge_g2_owned. exact Blk. }
  destruct msg as [bs|].
  2: { rewrite (ge_k_ret_eq err None g (or_introl eq_refl)). apply Hpure. left. split; [reflexivity| exact Hmsg]. }
  destruct (Z.eq_dec err Z_MEM_ERROR) as [Em|Hne].
  { rewrite (ge_k_ret_eq err (Some bs) g (or_intror Em)). apply Hpure. right. exact Em. }
  clear Hpure.
  destruct Hmsg as (Hcm & Hro & Hbl & Ew2 & HM0 & HM1 & Hlit & Hsl). specialize (Hlit Hne).
  destruct (Hsl Hne) as (sl & Hrosl & Hsl8 & Hslb). clear Hsl. subst w2.
  assert (Hbl0 : 0 <= zlen bs) by (unfold zlen; lia).
  assert (Hpl0 : 0 <= zlen (snd (g_path g))) by (unfold zlen; lia).
  (* to the first strlen *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc mo0 _
           (fun ms' => exists hv, (hv = 0 \/ hv = x_have (g_x g))
                         /\ ge_g2 err g = set_err err (set_have hv (set_msg None g))
                         /\ ge_atS1 g hv err M A Orest O0 sp gp tp lo c s m Σ0 Σ st nxt inp outp start skip how eof past
                              rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms') cf Hms HA).
  { intros ms H14. exact (geA_t14s g err M A Orest O0 sp gp tp lo c s st m Σ0 Σ nxt inp outp start skip how eof past rst
                            pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms Herr Hne ltac:(unfold SEGTOP_A in *; lia)
                            EA HA0 HA1 HE3 HsA Hlo80 H14). }
  intros ms1 c1 (hv & Hhv & Eg2 & m1 & junk & u0 & u1 & u2 & x2 & x3 & x4 & x5 & x6 & x7 & u3 & u4 & u5 & u6 & F1 & fc1 &
                 -> & Hfc1 & HI1 & Bcr1 & Blen1 & FR1 & Hhead1) HAs1.
  rewrite (ge_k_some_eq err bs g hv Hne Eg2).
  set (L1 := zlen (snd (g_path g))) in *. set (L2 := zlen bs) in *. set (PP := addr (fst (g_path g))) in *.
  set (O1 := (g_self g, GZ_STATE_SIZE) :: Orest) in *.
  assert (Hinc1 : incl Orest O1) by (intros x Hx; right; exact Hx).
  (* strlen(path): a pure callee *)
  pose proof HI1 as (Henv1 & Hfr1 & Hk1 & Hmi1 & HART1 & Hst1 & Hlive1 & Hcl1 & Hcf1 & Hbd1 & Efr1 & Esp1 & Hlk1).
  destruct (ge_path_facts Σ m1 g O1 Orest HART1 Hlive1 Hinc1 Hpin) as (Hpsl1 & Hpacc1 & Hprng1).
  pose proof (Hstrlen O1 PP (snd (g_path g))) as HS. unfold call_contract_A in HS. rewrite Hcpc_s in HS.
  eapply (implMA_pure_seq nstep Hnobs L1 st).
  { eapply HS.
    15: exact HAs1.
    - split; [exact Henv1| split; [exact Htp| split; [exact Hlive1| split; [exact Hcl1| split; [exact Hcf1| exact Hbd1]]]]].
    - split; [exact (ge_path_carry A Orest m m1 (fst (g_path g)) (snd (g_path g)) Hk1 Hpin Hpath)|].
      split; [left; exists (fst (g_path g)), (L1 + 1); split; [right; exact Hpin| split; [reflexivity| lia]]|].
      split; [exact Hpsl1| reflexivity].
    - constructor; [| constructor]. intros _. split; [exact Hpacc1| exact Hprng1].
    - rewrite Esp80. lia.
    - exact Esp16.
    - exact Hfc1.
    - exact (pin_fdfs_only PMc mo0 Hfd).
    - exact (pin_mat_stable PMc mo0 Hms).
    - exact HART1.
    - split; [rewrite Esp80; exact Hst1|]. split; [rewrite Esp1; exact Hsp0|].
      split; [rewrite Esp80; unfold RT_STACK; lia|]. split; [rewrite Esp80; lia| exact Esp16].
    - rewrite Esp80. pose proof (rt_ceil_vsh RT Σ0 Σ Bvs) as Ec. lia.
    - rewrite Efr1. lia.
    - lia.
    - lia. }
  intros c2 (Σ2 & HA2 & Hfr2 & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  (* to the second strlen *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model c2) _
           (ge_atX 0x88e38 0x47384 (wz (A + 120)) (wz M) (wz (A + 128)) (wz L1) g hv err M 0 A Orest O0 O1 sp gp tp lo
              c s m Σ0 Σ2 st nxt inp outp start skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 <= rt_credit RT Σ2 /\ (length (rt_live RT Σ2) <= length (rt_live RT Σ0))%nat))
           c2 mat_stable_true (asta_pin RT Σ2 _ _ c2 HA2)).
  { intros ms [Hpost Haft].
    exact (geA_aS1 g hv err M L1 A Orest O0 sp gp tp lo c s st st m m1 Σ0 Σ Σ2 nxt inp outp start skip how eof past rst
             pad0 pad1 junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms EA Hlo80 HI1 Bcr1 Blen1 FR1 Hhead1 Hfr2 Hcr2
             Hsp02 Hlv2 Hlk2 Hpost Haft). }
  intros ms2 c3 (m2 & junk2 & v0 & v1 & v2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & v3 & v4 & v5 & v6 & F3 & fc3 & -> & Hfc3 &
                 HI2 & [Bcr2 Blen2] & FR2 & Hhead2) HAs2.
  (* strlen(msg): a pure callee *)
  pose proof HI2 as (Henv2 & Hfr2' & Hk2 & Hmi2 & HART2 & Hst2 & Hlive2 & Hcl2 & Hcf2 & Hbd2 & Efr2 & Esp2 & Hlk2').
  destruct (ge_msg_facts Σ2 m2 M bs sl HART2 Hmi2 Hlit Hrosl Hsl8 Hslb) as (Hmsl2 & Hmacc2 & Hmrng2).
  pose proof (Hstrlen O1 M bs) as HS2. unfold call_contract_A in HS2. rewrite Hcpc_s in HS2.
  eapply (implMA_pure_seq nstep Hnobs L2 st).
  { eapply HS2.
    15: exact HAs2.
    - split; [exact Henv2| split; [exact Htp| split; [exact Hlive2| split; [exact Hcl2| split; [exact Hcf2| exact Hbd2]]]]].
    - split; [exact (ge_ro_cstr_carry m m2 M bs Hcm Hro Hmi2)|].
      split; [right; left; exact Hro|]. split; [exact Hmsl2| reflexivity].
    - constructor; [| constructor]. intros _. split; [exact Hmacc2| exact Hmrng2].
    - rewrite Esp80. lia.
    - exact Esp16.
    - exact Hfc3.
    - exact (pin_fdfs_only _ (cfg_model c2) fdfs_only_true).
    - exact (pin_mat_stable _ (cfg_model c2) mat_stable_true).
    - exact HART2.
    - split; [rewrite Esp80; exact Hst2|]. split; [rewrite Esp2; exact Hsp0|].
      split; [rewrite Esp80; unfold RT_STACK; lia|]. split; [rewrite Esp80; lia| exact Esp16].
    - rewrite Esp80. pose proof (rt_ceil_vsh RT Σ0 Σ2 (eq_trans Hvs2 Bvs)) as Ec. lia.
    - rewrite Efr2. lia.
    - lia.
    - lia. }
  intros c4 (Σ3 & HA3 & Hfr3 & Hcr3 & Hsp03 & Hvs3 & Hlv3 & Hlk3).
  (* to malloc *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ3 (fun _ => True) (cfg_model c4) _
           (ge_atX 0x88e44 0x58a70 (wz (A + 120)) (wz (L1 + L2 + 3)) (wz (A + 128)) (wz L1) g hv err M 0 A Orest O0 O1
              sp gp tp lo c s m Σ0 Σ3 st nxt inp outp start skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8
              s9 s10 s11 (rt_credit RT Σ0 <= rt_credit RT Σ3 /\ (length (rt_live RT Σ3) <= length (rt_live RT Σ0))%nat))
           c4 mat_stable_true (asta_pin RT Σ3 _ _ c4 HA3)).
  { intros ms [Hpost Haft].
    exact (geA_aS2 g hv err M L1 L2 A Orest O0 sp gp tp lo c s st st m m2 Σ0 Σ2 Σ3 nxt inp outp start skip how eof past
             rst pad0 pad1 junk2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms EA Hlo80 ltac:(lia) ltac:(lia) HI2 Bcr2 Blen2
             FR2 Hhead2 Hfr3 Hcr3 Hsp03 Hlv3 Hlk3 Hpost Haft). }
  intros ms3 c5 (m3 & junk3 & w0 & w1 & w2 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & w3 & w4 & w5 & w6 & F5 & fc5 & -> & Hfc5 &
                 HI3 & [Bcr3 Blen3] & FR3 & Hhead3) HAs3.
  (* malloc(L1 + L2 + 3): the runtime's, never NULL *)
  pose proof HI3 as (Henv3 & Hfr3' & Hk3 & Hmi3 & HART3 & Hst3 & Hlive3 & Hcl3 & Hcf3 & Hbd3 & Efr3 & Esp3 & Hlk3').
  pose proof (af_sp0_range RT AF Σ3 m3 HART3) as Hsp0r.
  rewrite gbind_mbind.
  pose proof (Hmalloc O1 (L1 + L2 + 3) ltac:(lia) ltac:(unfold O1; cbn [length]; lia)) as HM.
  rewrite Hcpc_m in HM.
  eapply (implMA_callAu RT nstep Hnobs env frame addr cl_live cl_frames).
  17: exact HAs3.
  - exact HM.
  - apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact ge_site_m|].
    left. rewrite !unsigned_lit by (unfold SEGTOP_A, STACK_WIN, USTACK_TOP in *; lia).
    unfold SEGTOP_A, STACK_WIN in *. lia.
  - split; [exact Henv3| split; [exact Htp| split; [exact Hlive3| split; [exact Hcl3| split; [exact Hcf3| exact Hbd3]]]]].
  - reflexivity.
  - constructor.
  - rewrite Esp80. lia.
  - exact Esp16.
  - exact Hfc5.
  - exact (pin_fdfs_only _ (cfg_model c4) fdfs_only_true).
  - exact (pin_mat_stable _ (cfg_model c4) mat_stable_true).
  - exact HART3.
  - split; [rewrite Esp80; exact Hst3|]. split; [rewrite Esp3; exact Hsp0|].
    split; [rewrite Esp80; unfold RT_STACK; lia|]. split; [rewrite Esp80; lia| exact Esp16].
  - rewrite Esp80. pose proof (rt_ceil_vsh RT Σ0 Σ3 (eq_trans Hvs3 (eq_trans Hvs2 Bvs))) as Ec. lia.
  - rewrite Efr3. lia.
  - rewrite (ge_mcost (L1 + L2 + 3)) by lia. lia.
  - lia.
  - intros r st5 cf5 (Σ4 & HA4 & Hfr4 & Hcr4 & Hsp04 & Hvs4 & Hlv4 & Hlk4).
    set (n := L1 + L2 + 3) in *.
    rewrite (ge_mcost n) in Hcr4 by (unfold n; lia).
    (* malloc's return to the third strlen *)
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ4 (fun _ => True) (cfg_model cf5) _
             (fun ms' => exists q : ptr, r = Some q /\ 0 < addr q /\ addr q + n < 2 ^ 63
                /\ (exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at bsegs (ms_mem ms') (addr q) bs)
                /\ Forall (fun iv => addr q + n <= fst iv \/ snd iv <= addr q) (fp_of addr O1)
                /\ ge_atX 0x88e6c 0x47384 (wz PP) (wz PP) (wz (A + 128)) (wz (addr q)) g hv err M (addr q) A Orest O0
                     ((q, n) :: O1) sp gp tp lo c s m Σ0 Σ4 st5 nxt inp outp start skip how eof past rst pad0 pad1 ra s0
                     s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                     (rt_credit RT Σ0 - mcost n <= rt_credit RT Σ4
                      /\ (length (rt_live RT Σ4) <= length (rt_live RT Σ0) + 1)%nat) ms')
             cf5 mat_stable_true (asta_pin RT Σ4 _ _ cf5 HA4)).
    { intros ms [Hpost Haft].
      pose proof (geA_aM g hv err M L1 n r A Orest O0 sp gp tp lo c s st st5 m m3 Σ0 Σ3 Σ4 nxt inp outp start skip how
                    eof past rst pad0 pad1 junk3 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms EA HA0 HA1 HE3 HsA Hlo80
                    ltac:(unfold n; lia) HI3 Bcr3 Blen3 FR3 Hhead3 Hfr4 ltac:(rewrite (ge_mcost n) by (unfold n; lia); lia)
                    Hsp04 Hlv4 Hlk4 Hpost Haft) as W.
      eapply evt_mono; [exact W|]. intros ms' (q & Er & Hq0 & Hq1 & Hbq & Hqs & HX). exists q.
      split; [exact Er|]. split; [exact Hq0|]. split; [exact Hq1|]. split; [exact Hbq|]. split; [exact Hqs|].
      destruct HX as (mx & jx & a & b & cc & d & e & f & h & i & j & k & l & o & p & q' & Fx & fcx & Ex & Hfx & HIx &
                      [Bx1 Bx2] & FRx & Hhx).
      exists mx, jx, a, b, cc, d, e, f, h, i, j, k, l, o, p, q', Fx, fcx.
      split; [exact Ex|]. split; [exact Hfx|]. split; [exact HIx|]. split; [split; [lia| exact Bx2]|].
      split; [exact FRx| exact Hhx]. }
    intros ms4 c6 (q & -> & Hq0 & Hq1 & Hbq & Hqsep & m4 & junk4 & k0 & k1 & k2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & k3 &
                   k4 & k5 & k6 & F6 & fc6 & -> & Hfc6 & HI4 & [Bcr4 Blen4] & FR4 & Hhead4) HAs4.
    cbv beta iota.
    set (O4 := (q, n) :: O1) in *.
    assert (Hinc4 : incl Orest O4) by (intros x Hx; right; right; exact Hx).
    (* strlen(path) again *)
    pose proof HI4 as (Henv4 & Hfr4' & Hk4 & Hmi4 & HART4 & Hst4 & Hlive4 & Hcl4 & Hcf4 & Hbd4 & Efr4 & Esp4 & Hlk4').
    destruct (ge_path_facts Σ4 m4 g O4 Orest HART4 Hlive4 Hinc4 Hpin) as (Hpsl4 & Hpacc4 & Hprng4).
    pose proof (Hstrlen O4 PP (snd (g_path g))) as HS3. unfold call_contract_A in HS3. rewrite Hcpc_s in HS3.
    eapply (implMA_pure_seq nstep Hnobs L1 st5).
    { eapply HS3.
      15: exact HAs4.
      - split; [exact Henv4| split; [exact Htp| split; [exact Hlive4| split; [exact Hcl4| split; [exact Hcf4| exact Hbd4]]]]].
      - split; [exact (ge_path_carry A Orest m m4 (fst (g_path g)) (snd (g_path g)) Hk4 Hpin Hpath)|].
        split; [left; exists (fst (g_path g)), (L1 + 1); split; [right; right; exact Hpin| split; [reflexivity| lia]]|].
        split; [exact Hpsl4| reflexivity].
      - constructor; [| constructor]. intros _. split; [exact Hpacc4| exact Hprng4].
      - rewrite Esp80. lia.
      - exact Esp16.
      - exact Hfc6.
      - exact (pin_fdfs_only _ (cfg_model cf5) fdfs_only_true).
      - exact (pin_mat_stable _ (cfg_model cf5) mat_stable_true).
      - exact HART4.
      - split; [rewrite Esp80; exact Hst4|]. split; [rewrite Esp4; exact Hsp0|].
        split; [rewrite Esp80; unfold RT_STACK; lia|]. split; [rewrite Esp80; lia| exact Esp16].
      - rewrite Esp80.
        pose proof (rt_ceil_vsh RT Σ0 Σ4 (eq_trans Hvs4 (eq_trans Hvs3 (eq_trans Hvs2 Bvs)))) as Ec. lia.
      - rewrite Efr4. lia.
      - lia.
      - lia. }
    intros c7 (Σ5 & HA5 & Hfr5 & Hcr5 & Hsp05 & Hvs5 & Hlv5 & Hlk5).
    (* to the fourth strlen *)
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ5 (fun _ => True) (cfg_model c7) _
             (ge_atX 0x88e78 0x47384 (wz PP) (wz M) (wz L1) (wz (addr q)) g hv err M (addr q) A Orest O0 O4 sp gp tp lo
                c s m Σ0 Σ5 st5 nxt inp outp start skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 (rt_credit RT Σ0 - mcost n <= rt_credit RT Σ5
                     /\ (length (rt_live RT Σ5) <= length (rt_live RT Σ0) + 1)%nat))
             c7 mat_stable_true (asta_pin RT Σ5 _ _ c7 HA5)).
    { intros ms [Hpost Haft].
      apply (geA_aS3 g hv err M L1 n q A Orest O0 sp gp tp lo c s st5 st5 m m4 Σ0 Σ4 Σ5 nxt inp outp start skip how eof
               past rst pad0 pad1 junk4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               (rt_credit RT Σ0 - mcost n <= rt_credit RT Σ5
                /\ (length (rt_live RT Σ5) <= length (rt_live RT Σ0) + 1)%nat)
               ms EA Hlo80 HI4 FR4 Hhead4 Hfr5 Hsp05 Hlk5 Hpost Haft).
      split; lia. }
    intros ms5 c8 (m5 & junk5 & l0 & l1 & l2 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & l3 & l4 & l5 & l6 & F8 & fc8 & -> & Hfc8 &
                   HI5 & [Bcr5 Blen5] & FR5 & Hhead5) HAs5.
    (* strlen(msg) again *)
    pose proof HI5 as (Henv5 & Hfr5' & Hk5 & Hmi5 & HART5 & Hst5 & Hlive5 & Hcl5 & Hcf5 & Hbd5 & Efr5 & Esp5 & Hlk5').
    destruct (ge_msg_facts Σ5 m5 M bs sl HART5 Hmi5 Hlit Hrosl Hsl8 Hslb) as (Hmsl5 & Hmacc5 & Hmrng5).
    pose proof (Hstrlen O4 M bs) as HS4. unfold call_contract_A in HS4. rewrite Hcpc_s in HS4.
    eapply (implMA_pure_seq nstep Hnobs L2 st5).
    { eapply HS4.
      15: exact HAs5.
      - split; [exact Henv5| split; [exact Htp| split; [exact Hlive5| split; [exact Hcl5| split; [exact Hcf5| exact Hbd5]]]]].
      - split; [exact (ge_ro_cstr_carry m m5 M bs Hcm Hro Hmi5)|].
        split; [right; left; exact Hro|]. split; [exact Hmsl5| reflexivity].
      - constructor; [| constructor]. intros _. split; [exact Hmacc5| exact Hmrng5].
      - rewrite Esp80. lia.
      - exact Esp16.
      - exact Hfc8.
      - exact (pin_fdfs_only _ (cfg_model c7) fdfs_only_true).
      - exact (pin_mat_stable _ (cfg_model c7) mat_stable_true).
      - exact HART5.
      - split; [rewrite Esp80; exact Hst5|]. split; [rewrite Esp5; exact Hsp0|].
        split; [rewrite Esp80; unfold RT_STACK; lia|]. split; [rewrite Esp80; lia| exact Esp16].
      - rewrite Esp80.
        pose proof (rt_ceil_vsh RT Σ0 Σ5 (eq_trans Hvs5 (eq_trans Hvs4 (eq_trans Hvs3 (eq_trans Hvs2 Bvs))))) as Ec.
        lia.
      - rewrite Efr5. lia.
      - lia.
      - lia. }
    intros c9 (Σ6 & HA6 & Hfr6 & Hcr6 & Hsp06 & Hvs6 & Hlv6 & Hlk6).
    (* the epilogue and snprintf's arguments *)
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ6 (fun _ => True) (cfg_model c9) _
             (ge_atP g hv err M (L1 + L2 + 3) q n A Orest O0 ra sp gp tp lo c s m Σ0 Σ6 st5 nxt inp outp start skip how
                eof past rst pad0 pad1 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                (rt_credit RT Σ0 - mcost n <= rt_credit RT Σ6
                 /\ (length (rt_live RT Σ6) <= length (rt_live RT Σ0) + 1)%nat))
             c9 mat_stable_true (asta_pin RT Σ6 _ _ c9 HA6)).
    { intros ms [Hpost Haft].
      apply (geA_aS4 g hv err M L1 L2 n q A Orest O0 sp gp tp lo c s st5 st5 m m5 Σ0 Σ5 Σ6 nxt inp outp start skip how eof
               past rst pad0 pad1 junk5 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               (rt_credit RT Σ0 - mcost n <= rt_credit RT Σ6
                /\ (length (rt_live RT Σ6) <= length (rt_live RT Σ0) + 1)%nat)
               ms EA Hlo80 Henv0 ltac:(lia) ltac:(lia) HI5 FR5 Hhead5 Hfr6 Hsp06 Hlk6 Hpost Haft).
      split; lia. }
    intros ms6 c10 (m6 & n0 & n1 & n2 & n6 & n7 & n3 & n4 & n5 & n8 & F10 & fc10 & -> & Hfc10 & Henv6 & Hfr6' & Hk6 &
                    Hmi6 & HART6 & Hst6 & Efr6 & Esp6 & Hlk6' & [Bcr6 Blen6] & Hhead6) HAs6.
    rewrite (ge_mcost n) in Bcr6 by (unfold n; lia).
    (* snprintf(q, n, "%s%s%s", path, ": ", msg), returning to gz_error's caller *)
    pose proof Henv6 as [Henv6e [_ [Hlive6 [Hcl6 [Hcf6 Hbd6]]]]].
    destruct (ge_path_facts Σ6 m6 g O4 Orest HART6 Hlive6 Hinc4 Hpin) as (Hpsl6 & Hpacc6 & Hprng6).
    destruct (ge_msg_facts Σ6 m6 M bs sl HART6 Hmi6 Hlit Hrosl Hsl8 Hslb) as (Hmsl6 & Hmacc6 & Hmrng6).
    destruct LITS as [(Hf0 & Hf1 & Hfacc) (Hc0 & Hc1 & Hcacc)].
    assert (Hqlive : In (addr q, n) (rt_live RT Σ6)) by (inversion Hlive6; assumption).
    pose proof (af_acc_live RT AF Σ6 m6 _ _ HART6 Hqlive) as (_ & Hqacc).
    assert (Hz2 : zlen [58; 32] = 2) by reflexivity.
    pose proof (Hsnp [] O1 q n 0x21240 PP 0x21260 M (snd (g_path g)) [58; 32] bs
                  ltac:(rewrite Hz2; unfold L1, L2 in *; lia) ltac:(rewrite Hz2; unfold n, L1, L2 in *; lia)
                  ltac:(unfold n, L1, L2 in *; lia)) as HP.
    unfold call_contract_A in HP. rewrite Hcpc_p in HP.
    rewrite gret_mret.
    change (implMA bsegs node nstep obsF
              (mbind (mret (zlen (snd (g_path g)) + zlen [58; 32] + zlen bs))
                 (fun _ : Z => mret (set_msg (Some (q, snd (g_path g) ++ [58; 32] ++ bs))
                                       (set_err err (set_have hv (set_msg None g)))))) st5
              (ge_Q g err (Some bs) A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ0 O0 ra sp gp tp s0 s1 s2
                 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) c10).
    eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
    16: exact HAs6.
    + exact HP.
    + exact Henv6.
    + split; [reflexivity|]. split; [reflexivity|]. split; [exact Hq0|]. split; [exact Hq1|].
      split; [apply ro_bytes_b_sound; vm_compute; reflexivity|]. split; [reflexivity|].
      split; [exact (ge_path_carry A Orest m m6 (fst (g_path g)) (snd (g_path g)) Hk6 Hpin Hpath)|].
      split; [left; exists (fst (g_path g)), (L1 + 1); split; [right; exact Hpin| split; [reflexivity| lia]]|].
      split; [exact Hpsl6|]. split; [reflexivity|].
      split.
      { split.
        - apply ro_bytes_at; [exact Hmi6| lia| cbn; lia| apply ro_bytes_b_sound; vm_compute; reflexivity].
        - apply Forall_cons; [lia| apply Forall_cons; [lia| apply Forall_nil]]. }
      split; [right; left; apply ro_bytes_b_sound; vm_compute; reflexivity|].
      split.
      { exists (gz_bytes [0; 0; 0; 0; 0]). split; [| cbn; lia].
        apply ro_bytes_at; [exact Hmi6| lia| cbn; lia| apply ro_bytes_b_sound; vm_compute; reflexivity]. }
      split; [reflexivity|].
      split; [exact (ge_ro_cstr_carry m m6 M bs Hcm Hro Hmi6)|].
      split; [right; left; exact Hro|]. split; [exact Hmsl6| reflexivity].
    + cbn [zlen fmt_sssA length Z.of_nat Pos.of_succ_nat].
      repeat apply Forall_cons; try apply Forall_nil; intros _.
      * split; [exact Hqacc| left; exists (addr q), n; split; [exact Hqlive| lia]].
      * split; [exact (Hfacc Σ6 m6 HART6)| right; right; right; change (zlen fmt_sssA + 1) with 7; split; lia].
      * split; [exact Hpacc6| exact Hprng6].
      * split; [exact (Hcacc Σ6 m6 HART6)| right; right; right; change (zlen [58; 32] + 1) with 3; split; lia].
      * split; [exact Hmacc6| exact Hmrng6].
    + lia.
    + exact Hsp.
    + exact Hfc10.
    + exact (pin_fdfs_only _ (cfg_model c9) fdfs_only_true).
    + exact (pin_mat_stable _ (cfg_model c9) mat_stable_true).
    + exact HART6.
    + split; [exact Hst6|]. split; [rewrite Esp6; exact Hsp0|]. split; [unfold RT_STACK; lia|].
      split; [lia| exact Hsp].
    + assert (Evs6 : rt_vsh RT Σ6 = rt_vsh RT Σ0)
        by exact (eq_trans Hvs6 (eq_trans Hvs5 (eq_trans Hvs4 (eq_trans Hvs3 (eq_trans Hvs2 Bvs))))).
      pose proof (rt_ceil_vsh RT Σ0 Σ6 Evs6) as Ec. lia.
    + rewrite Efr6. lia.
    + lia.
    + lia.
    + intros len st7 cf7 (Σ7 & HA7 & Hfr7 & Hcr7 & Hsp07 & Hvs7 & Hlv7 & Hlk7).
      apply (implMA_ret bsegs node nstep obsF (fun mo => conj eq_refl eq_refl)).
      unfold ge_Q. exists Σ7. split.
      { eapply asta_mono; [exact HA7|]. intros ms' [Hpost Haft].
        exact (geA_fin g hv err bs q n A Orest Σ7 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st5 st7 m m6 lo
                 nxt inp outp start skip how eof past rst pad0 pad1 len ms' EA Hhv Hne eq_refl Hq0 Hq1 Hqsep Hfr6' Hk6
                 Hhead6 Hpost Haft). }
      split; [rewrite Hfr7; exact Efr6|]. split; [lia|]. split; [rewrite Hsp07; exact Esp6|].
      split; [exact (eq_trans Hvs7 (eq_trans Hvs6 (eq_trans Hvs5 (eq_trans Hvs4 (eq_trans Hvs3 (eq_trans Hvs2 Bvs))))))|].
      split; [lia|].
      pose proof (live_keep_trans _ _ _ _ _ _ _ Hlk6' Hlk7) as Hlk'.
      cbn [g_self set_msg set_err set_have set_x msg_allocs g_msg app].
      assert (Ezl : zlen (snd (g_path g) ++ [58; 32] ++ bs) + 1 = n)
        by (unfold n, L1, L2; unfold zlen; rewrite !length_app; cbn [length]; lia).
      rewrite Ezl. eapply live_keep_perm_r; [apply perm_swap| exact Hlk'].
Qed.

(** ** gz_error's contract *)

Theorem gz_error_okA : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Proof using LITS Hsnp Hstrlen Hmalloc Hfree Hlv_e Hcr_e Hnobs AF Hlaws Halign client Hstk_rt Hstk_p Hstk_s Hstk_m Hstk_f Hcstk Hcpc_p Hcpc_s Hcpc_m Hcpc_f Hpc cstack_of cpc_of gbind_mbind gret_mret.
  unfold gz_error_stmtA, call_contract_A.
  intros g err msg M Orest nxt inp outp start skip how eof past rst pad0 pad1 Herr Herr0 HA0 HA1 Hplen Hpin Horl HE3
         HE4 HE5.
  cbv zeta.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  remember (addr (g_self g)) as A eqn:EA.
  unfold GZ_STATE_SIZE in HA1, HE3. unfold in_int in Herr, Herr0. unfold msg_ok in HE4.
  destruct Hpre as (Hhead & Hpath & Ea0 & Ea1 & Hmsg). subst a0 a1.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo80 : lo + 80 <= bv_unsigned sp) by lia.
  assert (Esp80 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply ge_sp80; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -80)) mod 16 = 0).
  { rewrite Esp80. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  pose proof (af_sp0_range RT AF Σ m HART) as Hsp0r.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hss. cbn [fp_of map fst snd] in Hss. apply Forall_cons_iff in Hss.
  destruct Hss as [HsA _]. cbn [fst snd] in HsA. rewrite <- EA in HsA. unfold GZ_STATE_SIZE in HsA.
  pose proof (Hcstk CFree) as HcF.
  (* the message argument lies below the frame (free's unwind) *)
  assert (Hw2 : bv_unsigned a2 < bv_unsigned sp + -80).
  { destruct msg as [bs|].
    - destruct Hmsg as (_ & _ & _ & -> & HM0 & HM1 & _).
      assert (Hbl0 : 0 <= zlen bs) by (unfold zlen; lia).
      unfold SEGTOP_A, STACK_WIN in *. rewrite unsigned_lit by lia. lia.
    - subst a2. rewrite unsigned_lit by lia. lia. }
  unfold head_cells in Hhead.
  change (implMA bsegs node nstep obsF (gz_error gops g err msg) s
            (ge_Q g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ
               ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ Orest) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s
               m lo) cf).
  rewrite gz_error_split. apply implMA_gbind. unfold ge_head.
  destruct (g_msg g) as [[p bs0]|] eqn:Emsg.
  - (* an old message: freed (its error is not Z_MEM_ERROR) *)
    assert (Hge : g_err g <> Z_MEM_ERROR)
      by (intros E; first [discriminate (HE4 E) | rewrite (HE4 E) in Emsg; discriminate Emsg]).
    pose proof (HE5 p bs0 eq_refl) as Hp.
    replace (negb (g_err g =? Z_MEM_ERROR)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Hge).
    unfold msg_allocs in Henv, Henv0, Hlive, Hbd |- *. rewrite Emsg in Henv, Henv0, Hlive, Hbd |- *.
    cbn [app] in Henv, Henv0, Hlive, Hbd |- *.
    unfold msg_addr in Hhead. rewrite Emsg in Hhead.
    rewrite gbind_mbind.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
             (ge_atF g p err a2 A Orest sp gp tp lo c s m Σ ((g_self g, GZ_STATE_SIZE) :: (p, zlen bs0 + 1) :: Orest) nxt
                inp outp start skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a5 a6 a7
                t3 t4 t5 t6 F fc) cf Hms HAp).
    { intros ms <-. exact (geA_w0s g p (zlen bs0 + 1) err A Orest ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5
                             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ nxt inp outp start skip how eof past rst pad0
                             pad1 a2 EA HA0 ltac:(lia) Herr0 Hge Henv Hhead Hp Hlo HART Hcall). }
    intros ms1 c1 (m1 & junk & a3' & a4' & -> & HI1 & FR1 & Hhead1) HAs1.
    pose proof HI1 as (Henv1 & Hfr1 & Hk1 & Hmi1 & HART1 & Hst1 & Hlive1 & Hcl1 & Hcf1 & Hbd1 & Efr1 & Esp1 & Hlk1).
    pose proof (Hfree [(g_self g, GZ_STATE_SIZE)] Orest p (zlen bs0 + 1)) as HF. rewrite Hcpc_f in HF.
    eapply (implMA_callAu RT nstep Hnobs env frame addr cl_live cl_frames).
    17: exact HAs1.
    + exact HF.
    + apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact ge_site_f|].
      left. rewrite Esp80. exact Hw2.
    + split; [exact Henv1| split; [exact Htp| split; [exact Hlive1| split; [exact Hcl1| split; [exact Hcf1| exact Hbd1]]]]].
    + reflexivity.
    + constructor.
    + rewrite Esp80. lia.
    + exact Esp16.
    + exact Hfc.
    + exact (pin_fdfs_only PMc (cfg_model cf) Hfd).
    + exact (pin_mat_stable PMc (cfg_model cf) Hms).
    + exact HART1.
    + split; [rewrite Esp80; exact Hst1|]. split; [exact Hsp0|].
      split; [rewrite Esp80; unfold RT_STACK; lia|]. split; [rewrite Esp80; lia| exact Esp16].
    + rewrite Esp80. lia.
    + lia.
    + pose proof ge_mcost1. lia.
    + lia.
    + intros [] st1 cf1 (Σ1 & HAf & Hfrf & Hcrf & Hsp0f & Hvsf & Hlvf & Hlkf).
      apply implMA_gret.
      apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _
               (ge_at14 g err a2 A Orest sp gp tp lo c s m Σ ((g_self g, GZ_STATE_SIZE) :: (p, zlen bs0 + 1) :: Orest) Σ1
                  st1 nxt inp outp start skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
               cf1 mat_stable_true (asta_pin RT Σ1 _ _ cf1 HAf)).
      { intros ms [Hpost Haft].
        exact (geA_wafree g p (zlen bs0 + 1) err A Orest a2 sp gp tp lo c s st1 m m1 Σ Σ1 nxt inp outp start skip how eof
                 past rst pad0 pad1 junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms EA HA0 ltac:(lia) HE3 HsA Hlo80 HI1
                 FR1 Hhead1 Hfrf Hcrf Hsp0f Hlvf Hlkf Hpost Haft). }
      intros ms2 c2 H14 HA14.
      apply (ge_tailA g err msg M A Orest ((g_self g, GZ_STATE_SIZE) :: (p, zlen bs0 + 1) :: Orest) Σ Σ1 st1
               (fun _ => True) (cfg_model cf1) c2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp
               start skip how eof past rst pad0 pad1 a2 Herr EA HA0 ltac:(lia) Hplen Hpin Horl HE3 HsA Henv0 Htp Hlo Hsp
               Hcall Hceil Hfk Hcr Hlvr Hpath Hmsg Hfrf ltac:(lia) Hsp0f Hvsf ltac:(lia) Hlkf mat_stable_true
               fdfs_only_true).
      eapply asta_mono; [exact HA14|]. intros x <-. exact H14.
  - (* no old message *)
    apply implMA_gret.
    replace (ge_k err msg g) with (ge_k err msg (set_msg None g))
      by (f_equal; destruct g as [self x]; cbn in Emsg; subst; reflexivity).
    unfold msg_allocs in Henv, Henv0, Hlive, Hbd |- *. rewrite Emsg in Henv, Henv0, Hlive, Hbd |- *.
    cbn [app] in Henv, Henv0, Hlive, Hbd |- *.
    unfold msg_addr in Hhead. rewrite Emsg in Hhead.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
             (ge_at14 g err a2 A Orest sp gp tp lo c s m Σ ((g_self g, GZ_STATE_SIZE) :: Orest) Σ s nxt inp outp start
                skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf Hms HAp).
    { intros ms <-. exact (geA_w0n g err A Orest ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                             s11 t3 t4 t5 t6 F fc m c s lo Σ nxt inp outp start skip how eof past rst pad0 pad1 a2 EA HA0
                             ltac:(lia) Henv Hhead Hlo HART Hcall Hfc). }
    intros ms2 c2 H14 HA14.
    apply (ge_tailA g err msg M A Orest ((g_self g, GZ_STATE_SIZE) :: Orest) Σ Σ s PMc (cfg_model cf) c2 ra sp gp tp s0
             s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp start skip how eof past rst pad0 pad1 a2 Herr EA HA0
             ltac:(lia) Hplen Hpin Horl HE3 HsA Henv0 Htp Hlo Hsp Hcall Hceil Hfk Hcr Hlvr Hpath Hmsg eq_refl ltac:(lia)
             eq_refl eq_refl ltac:(lia) (live_keep_refl _ _ _) Hms Hfd).
    eapply asta_mono; [exact HA14|]. intros x <-. exact H14.
Qed.

End GzErr.
