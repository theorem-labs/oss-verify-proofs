(** * GzU.UGzErrorH2 — gzerror at MU in PLeafGE2's H2 form (              , 2026-11-04; the E-port's gzerror sites,
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
      U6's [up_gzerror_w] / [up_gzerror_r])

    MgU/GzR/PLeafGE2S's [gzerror_stmtH2_u] (PLeafGE2's statement at [usegs] / [gzio_pc_u], the message's address named
    by [PLeafGE2.errmsg_at]) proved at MU.  The walk is GzU/UGzLeaf's [gzerror_ok_u] (MU's gzerror, 0x17dd0: the
    handle's alignment check after the NULL test, [errnum]'s alignment check before the store, and the reload of
    [state->err] after it), with PLeafGE2's last step (the witnesses named by [errmsg_at]) and PLeafGE2's caller
    predicate [hok] in place of UGzLeaf's [api_ok].

    The theorem holds at [aclient client] (UGzLeaf: the caller's memory 4-aligned), not at [client]: at 0x17dfc MU's
    gzerror runs [and a2,a1,3; bnez a2,0x17e40], and 0x17e40 is [unimp].  So for a non-NULL [errnum] that is not
    4-aligned the call traps and never returns, and the statement at a [client] that allows such an address (GzEnv's
    [gclient] allows any byte range of the caller's frame) cannot hold.  No Axiom, no Admitted.  NEW. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzEnvLaws GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UTrap UGzLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import PLeafGE2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzContractsE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require GzStale.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzWriteApiE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import PLeafGE2S.
Import ListNotations.
Open Scope Z_scope.

Section ErrH2U.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Hypothesis frame_refl : forall c s m sp X, frame c s s m m sp X.
Hypothesis env_mem_inv : forall c s m O sp tp lo, env c s m O sp tp lo -> mem_inv usegs m.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable hok : option G -> Prop.
Hypothesis client_write : forall c s m m' f file sp tp lo E n,
  env c s m (owned dblocks iblocks f) sp tp lo -> hok f ->
  gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file f ->
  client c s sp E n -> munch [(E, E + n)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  env c s m' (owned dblocks iblocks f) sp tp lo
  /\ gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m' file f
  /\ frame c s s m m' sp [(E, E + n)].
Hypothesis client_sep : forall c s m O sp tp lo E n,
  env c s m O sp tp lo -> client c s sp E n ->
  Forall (fun iv => E + n <= fst iv \/ snd iv <= E) (fp_of addr O).
Hypothesis Halign : law_owned_align addr env.

(** UGzLeaf's helpers at [ImageU.usegs] (PLeafGE2S's image term). *)
Lemma gzf_msg_bytes_h2u : forall (s : St) m file g p bs,
  gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file (Some g) ->
  g_msg g = Some (p, bs) -> bytes_at usegs m (addr p) (gz_bytes (bs ++ [0])).
Proof.
  intros s m file g p bs [[_ Hrel] _] E.
  destruct Hrel as (nx & ip & op & st & sk & ni & no & ti & to & hw & eo & pa & rs & ao & q0 & q1 & q2 & q3 &
                    _ & _ & _ & Hmem & _).
  destruct Hmem as (_ & _ & _ & _ & Hmsg). exact (proj1 (Hmsg p bs E)).
Qed.

Lemma oom_bytes_h2u : forall m, mem_inv usegs m ->
  bytes_at usegs m (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x4cf)%Z) (gz_bytes (msg_out_of_memory ++ [0])).
Proof.
  intros m Hmi. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.
Lemma empty_bytes_h2u : forall m, mem_inv usegs m -> bytes_at usegs m (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x16a)%Z) (gz_bytes ([] ++ [0])).
Proof.
  intros m Hmi. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.

(** gzerror at MU, the message's address named, at [aclient client]. *)
Theorem gzerror_okH2_u :
  gzerror_stmtH2_u gops stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame (aclient client) hok.
Proof.
  unfold gzerror_stmtH2_u, gz_contract, call_contract. intros f file E Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv [[Hf Ha0] [Ha1 HE]] Hlo Hsp Hfc.
  rewrite gret_mret. apply implM_ret. subst a0 a1. unfold gzio_pc_u.
  destruct f as [g|].
  - pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
    pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal. rewrite <- Hfile in Hal.
    unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
    pose proof (env_mem_inv _ _ _ _ _ _ _ Henv) as Hmi.
    destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. clear Hzs.
    assert (Hnrw : not_rw g = true -> gzerror (Some g) = (None, None))
      by (intros Hr; unfold gzerror; rewrite Hr; reflexivity).
    assert (Hrwe : not_rw g = false -> gzerror (Some g) =
              (Some (if g_err g =? Z_MEM_ERROR then msg_out_of_memory
                     else match g_msg g with None => [] | Some (_, m0) => m0 end), Some (g_err g)))
      by (intros Hr; unfold gzerror; rewrite Hr; reflexivity).
    assert (Hmp : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63)
      by (intros p bs Em; exact (msg_addr_pos addr dblocks iblocks g p bs Hrng Em)).
    destruct (g_msg g) as [[p bs]|] eqn:Emsg;
      unfold msg_addr in Hhead; rewrite Emsg in Hhead;
      [pose proof (Hmp p bs eq_refl) as Hpp|];
      (destruct (Z.eq_dec E 0) as [HE0|HE0];
       [ subst E
       | destruct (HE HE0) as ((Hcl & HE4) & v & HEc);
         pose proof (client_sep c s m _ sp tp lo E 4 Henv Hcl) as Hsep; cbn [owned gz_allocs fp_of map] in Hsep; apply Forall_inv in Hsep; cbn [fst snd] in Hsep; rewrite <- Hfile in Hsep; unfold GZ_STATE_SIZE in Hsep;
         pose proof HEc as [[_ [HEa [HEb _]]] _]; cbn in HEb;
         pose proof (munch_refl [(E, E + 4)] m) as MU; pose proof (wmono_refl usegs m) as WM ]).
    all: zstep; br K; zstep; zstep; ubr KA; zstep; rewrite sx32_wz by lia; zstep; zstep; zstep; brf K2;
      [ apply mod64_int_eq_l in K2; [|lia|lia];
        assert (Hrw : not_rw g = false) by (unfold not_rw; rewrite K2; reflexivity)
      | zstep; zstep; zstep; brf K3;
        [ assert (Hrw : not_rw g = true)
            by (unfold not_rw; apply negb_true_iff, orb_false_iff; split; apply Z.eqb_neq;
                [ unfold GZ_READ; intros Ee; apply K3; rewrite Ee; reflexivity
                | unfold GZ_WRITE; intros Ee; apply K2; rewrite Ee; reflexivity ]);
          zstep; zstep; apply evt_done; unfold gz_post; do 18 eexists; split; [reflexivity|];
          split; [exact Hfc|]; split; [exact Henv|]; split; [apply frame_refl|]; split; [apply keeps_nil|];
          rewrite (Hnrw Hrw); cbn [fst snd]; split; [exact Hf0| split; [first [intros _; exists v; exact HEc| intros Hc; exfalso; apply Hc; reflexivity]| reflexivity]]
        | apply mod64_int_eq_l in K3; [|lia|lia];
          assert (Hrw : not_rw g = false) by (unfold not_rw; rewrite K3; reflexivity) ] ].
    all: zstep; (lazymatch goal with
                 | MU : munch _ _ _ |- _ => br KE; zstep; zstep; ubr KE4; zstep; rewrite sx32_wz by lia; zstep
                 | _ => try if_lit
                 end).
    all: zstep; rewrite sx32_wz by lia; zstep; zstep; brf Ke.
    all: lazymatch goal with
         | Ke : g_err _ mod _ <> _ |- _ =>
             zstep;
             lazymatch goal with
             | Hpp : 0 < addr _ < _ |- _ => zstep; first [br Km | idtac]; zstep
             | _ => zstep; first [if_lit | idtac]; zstep; zstep; zstep
             end
         | Ke : g_err _ mod _ = _ |- _ => zstep; zstep; zstep
         end.
    all: apply evt_done; unfold gz_post; do 18 eexists; split; [reflexivity|]; split; [exact Hfc|];
         rewrite (Hrwe Hrw); try rewrite Emsg; cbn [fst snd].
    all: lazymatch goal with
         | MU : munch _ _ _ |- _ =>
             destruct (client_write c s m _ (Some g) file sp tp lo E 4 Henv Hapi Hf0 Hcl MU WM Hmi)
               as (Henv' & Hgzf' & Hfr);
             split; [exact Henv'|];
             split; [replace (E =? 0) with false by (symmetry; apply Z.eqb_neq; exact HE0); exact Hfr|];
             split; [apply keeps_nil|];
             split; [exact Hgzf'|];
             split; [intros _; rewrite gzw_wz; exact HEc|]
         | _ =>
             split; [exact Henv|]; split; [apply frame_refl|]; split; [apply keeps_nil|];
             split; [exact Hf0|]; split; [intros Hc; exfalso; apply Hc; reflexivity|]
         end.
    (* PLeafGE2's last step: the witnesses named by [errmsg_at] *)
    all: lazymatch goal with
         | Ke : g_err _ mod _ = _ |- _ =>
             assert (Ee : g_err g = -4) by lia;
             assert (EA : errmsg_at addr (Some g) = (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x4cf)%Z)) by (unfold errmsg_at; rewrite Ee; reflexivity);
             rewrite EA, Ee; split; [reflexivity| apply oom_bytes_h2u; exact Hmi]
         | Ke : g_err _ mod _ <> _ |- _ =>
             assert (Ef : (g_err g =? Z_MEM_ERROR) = false)
               by (apply Z.eqb_neq; intros Ee; apply Ke; rewrite Ee; reflexivity);
             lazymatch goal with
             | Hpp : 0 < addr ?p < _ |- _ =>
                 assert (EA : errmsg_at addr (Some g) = addr p) by (unfold errmsg_at; rewrite Ef, Emsg; reflexivity);
                 rewrite EA, Ef; split; [reflexivity|];
                 first [ exact (gzf_msg_bytes_h2u _ _ _ _ _ _ Hgzf' Emsg)
                       | exact (gzf_msg_bytes_h2u _ _ _ _ _ _ Hf0 Emsg) ]
             | _ =>
                 assert (EA : errmsg_at addr (Some g) = (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x16a)%Z)) by (unfold errmsg_at; rewrite Ef, Emsg; reflexivity);
                 rewrite EA, Ef; split; [reflexivity| apply empty_bytes_h2u; exact Hmi]
             end
         end.
  - destruct Hf as [Hfile _]. cbn in Hfile. subst file.
    zstep. try if_lit. zstep.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv|]. split; [apply frame_refl|]. split; [apply keeps_nil|].
    split; [split; [reflexivity| intros g' Eg; discriminate]|]. cbn.
    split; [intros HE0; destruct (HE HE0) as (_ & v & HEc); exists v; exact HEc| reflexivity].
Qed.

End ErrH2U.

(** [gz_post] at a weaker result relation, at any image (GzP/GzRewindPG's [gz_post_mono] is at [psegs]). *)
Lemma gz_post_mono_u : forall (segs : list Segment) {St ptr Cl : Type}
    (env : Cl -> St -> (word -> option byte) -> list (ptr * Z) -> word -> word -> Z -> Prop)
    (frame : Cl -> St -> St -> (word -> option byte) -> (word -> option byte) -> word -> list (Z * Z) -> Prop)
    {A : Type} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl)
    (s : St) (m : word -> option byte) (lo : Z) (X K : list (Z * Z)) (O' : A -> list (ptr * Z))
    (R R' : A -> St -> (word -> option byte) -> word -> Prop) (r : A) (s' : St) (ms' : machine_state),
  (forall r s' m' a0', R r s' m' a0' -> R' r s' m' a0') ->
  gz_post segs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' ms' ->
  gz_post segs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R' r s' ms'.
Proof.
  intros segs St ptr Cl env frame A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R R' r s' ms'
    HR Hp.
  destruct Hp as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 &
                  E & H1 & H2 & H3 & H4 & H5).
  exists x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17.
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  apply HR. exact H5.
Qed.

(** gzerror on a failed write's handle ([GzWriteApiE.wfin]: live, or its stream finished with nothing pending): the
    handle back at [wfin] as it was, the errnum cell, and the message named by [errmsg_at] (U6's [up_gzerror_wfin]
    shape at [aclient client]; GzInst/GzErrMgE's [gwE_gzerror] at MU, generic in the instance). *)
Section ErrWfinU.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Hypothesis frame_refl : forall c s m sp X, frame c s s m m sp X.
Hypothesis env_mem_inv : forall c s m O sp tp lo, env c s m O sp tp lo -> mem_inv usegs m.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable hok : option G -> Prop.
(** [client_write] at the stream relation [zr]; the walk needs it at [zrd] and at "some flag" over [zrd]. *)
Definition cw_at (zr : bool -> mem -> Z -> DS -> Prop) : Prop := forall c s m m' f file sp tp lo E n,
  env c s m (owned dblocks iblocks f) sp tp lo -> hok f ->
  gzf usegs addr zr zri d_tin d_tout i_tin i_tout dblocks iblocks s m file f ->
  client c s sp E n -> munch [(E, E + n)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  env c s m' (owned dblocks iblocks f) sp tp lo
  /\ gzf usegs addr zr zri d_tin d_tout i_tin i_tout dblocks iblocks s m' file f
  /\ frame c s s m m' sp [(E, E + n)].
Hypothesis client_write : cw_at zrd.
Hypothesis client_writeE : cw_at (fun _ m0 S d => exists b, zrd b m0 S d).
Hypothesis client_sep : forall c s m O sp tp lo E n,
  env c s m O sp tp lo -> client c s sp E n ->
  Forall (fun iv => E + n <= fst iv \/ snd iv <= E) (fp_of addr O).
Hypothesis Halign : law_owned_align addr env.

Local Notation wfin' := (wfin usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

Theorem gzerror_wfin_u : forall (f : option G) (file E : Z),
  hok f ->
  gz_contract usegs gzio_pc_u stack_of dblocks iblocks env frame FGzerror f (gret gops (gzerror f))
    (if E =? 0 then [] else [(E, E + 4)]) (fun _ => f)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       wfin' s m file f /\ a0 = Z_to_bv 64 file /\ a1 = Z_to_bv 64 E
       /\ (E <> 0 -> aclient client c s sp E 4 /\ exists v, rw_cells usegs m E [C4 v]))
    (fun r s' m' a0' =>
       wfin' s' m' file f
       /\ match snd r with
          | Some e => E <> 0 -> rw_cells usegs m' E [C4 (gzw e)]
          | None => E <> 0 -> exists v, rw_cells usegs m' E [C4 v]
          end
       /\ match fst r with
          | None => a0' = Z_to_bv 64 0
          | Some bs => a0' = Z_to_bv 64 (errmsg_at addr f) /\ bytes_at usegs m' (errmsg_at addr f) (gz_bytes (bs ++ [0]))
          end).
Proof.
  intros f file E SRC.
  unfold gz_contract, call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv (Hwf & Ha0 & Ha1 & HE) Hlo Hsp Hfc.
  destruct Hwf as [Hf| [Hfe Hz]].
  - pose proof (@gzerror_okH2_u St ptr DS IS Cl gops gret_mret stack_of addr zrd zri d_tin d_tout i_tin i_tout
                  dblocks iblocks env frame frame_refl env_mem_inv client hok client_write client_sep Halign
                  f file E SRC) as H.
    unfold gzerror_stmtH2_u, gz_contract, call_contract in H.
    eapply implM_mono.
    + exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m c s lo Henv (conj (conj Hf Ha0) (conj Ha1 HE)) Hlo Hsp Hfc).
    + intros r s' ms' Hp. eapply gz_post_mono_u; [| exact Hp].
      intros r0 s'0 m'0 a0'0 (Hh & He & Hm). split; [left; exact Hh|]. split; [exact He| exact Hm].
  - (*        2026-11-12 (     at zlib 1.4, as GzU/UC2WKitE): gzf_e is at gz_rel_e; nothing is pending here, so the
       handle is not stale and gzerror's contract at gzf applies; its result goes back to gzf_e *)
    assert (Hfe' : gzf usegs addr (fun _ m0 S d => exists b, zrd b m0 S d) zri d_tin d_tout i_tin i_tout dblocks
                     iblocks s m file f).
    { destruct f as [g|]; [| exact Hfe].
      destruct (Hz g eq_refl) as [Ha00 _]. destruct Hfe as [[Hfile Hrel] Hok].
      exact (conj (conj Hfile (GzStale.gz_rel_e_long _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel (GzStale.in_short_ain0 g Ha00)))
               Hok). }
    pose proof (@gzerror_okH2_u St ptr DS IS Cl gops gret_mret stack_of addr (fun _ m0 S d => exists b, zrd b m0 S d)
                  zri d_tin d_tout i_tin i_tout dblocks iblocks env frame frame_refl env_mem_inv client hok
                  client_writeE client_sep Halign f file E SRC) as H.
    unfold gzerror_stmtH2_u, gz_contract, call_contract in H.
    eapply implM_mono.
    + exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m c s lo Henv (conj (conj Hfe' Ha0) (conj Ha1 HE)) Hlo Hsp Hfc).
    + intros r s' ms' Hp. eapply gz_post_mono_u; [| exact Hp].
      intros r0 s'0 m'0 a0'0 (Hh & He & Hm). split; [right; split; [| exact Hz]|].
      { destruct f as [g|]; [| exact Hh]. destruct Hh as [[Hfile' Hrel'] Hok'].
        split; [| exact Hok']. split; [exact Hfile'| exact (GzStale.gz_rel_to_e _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel')]. }
      split; [exact He| exact Hm].
Qed.

End ErrWfinU.
