(** * GzR.PLeafGE — gzerror at any handle predicate the caller's own writes keep (       , minigzip S1, 2026-11-03)
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)

           's GzR/PLeafG [gzerror_okG] (its proof unchanged) with its [api_okG] made an abstract handle predicate
    [hok]: the proof uses [api_okG] only through its [client_write] hypothesis (a write of the caller's errnum cell
    keeps [env] and the handle).  [gzerror_stmtH] is [GzReadContractsG.gzerror_stmtG] at [hok].  So a failed write's
    handle (GzWriteApiE's [werr]) with nothing of the caller's pending ([src_ok]) gets gzerror too: minigzip's
    gz_compress calls gzerror(out, &err) after a gzwrite that returned less than len. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContracts GzReadContractsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).


Section Leaf.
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
Hypothesis env_mem_inv : forall c s m O sp tp lo, env c s m O sp tp lo -> mem_inv psegs m.
(** A write inside the handle's own allocations, which it keeps, keeps [env] and frames the client. *)
Hypothesis env_own_write : forall c s m m' O sp tp lo,
  env c s m O sp tp lo ->
  munch (fp_of addr O) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  env c s m' O sp tp lo /\ frame c s s m m' sp [].
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
(** The handles gzerror is called on: any predicate [client_write] holds at. *)
Variable hok : option G -> Prop.
(** A write of the caller's own memory keeps [env] and the handle (whose memory, with no caller buffer pending,
    is the gz layer's: [api_okG]'s [src_ok]), and is the call's whole client footprint ([GzLeaf]'s hypothesis at
    [api_okG]; GzInst/GzObl's [gm_client_write] proves it from [src_ok] alone). *)
Hypothesis client_write : forall c s m m' f file sp tp lo E n,
  env c s m (owned dblocks iblocks f) sp tp lo -> hok f ->
  gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file f ->
  client c s sp E n -> munch [(E, E + n)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  env c s m' (owned dblocks iblocks f) sp tp lo
  /\ gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m' file f
  /\ frame c s s m m' sp [(E, E + n)].
(** The caller's own memory lies outside everything the gz layer owns. *)
Hypothesis client_sep : forall c s m O sp tp lo E n,
  env c s m O sp tp lo -> client c s sp E n ->
  Forall (fun iv => E + n <= fst iv \/ snd iv <= E) (fp_of addr O).

Local Notation gzc := (gz_contract psegs gzio_pc stack_of dblocks iblocks env frame).
Local Notation atf := (at_file psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation gzh := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rsame := (res_same psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(* (*         minigzip S1: cut (gzeof: minigzip does not link it) *): gzeof_okG cut (38 lines) *)

Lemma msg_addr_pos : forall g p bs,
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63.
Proof.
  intros g p bs H E. rewrite Forall_forall in H.
  assert (Hin : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g)).
  { unfold gz_fp, gz_allocs. cbn [fp_of map]. right.
    exact (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs E)). }
  specialize (H _ Hin). cbn in H. assert (0 <= zlen bs) by (unfold zlen; lia). lia.
Qed.

Lemma gzf_msg_bytes : forall (s : St) m file g p bs,
  gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file (Some g) ->
  g_msg g = Some (p, bs) -> bytes_at psegs m (addr p) (gz_bytes (bs ++ [0])).
Proof.
  intros s m file g p bs [[_ Hrel] _] E.
  destruct Hrel as (nx & ip & op & st & sk & ni & no & ti & to & hw & eo & pa & rs & ao & q0 & q1 & q2 & q3 &
                    _ & _ & _ & Hmem & _).
  destruct Hmem as (_ & _ & _ & _ & Hmsg). exact (proj1 (Hmsg p bs E)).
Qed.

(** The two strings gzerror returns from rodata. *)
Lemma oom_bytes : forall m, mem_inv psegs m ->
  bytes_at psegs m (symaddr (Symbols.Plain.Sec.s_rodata + 0x4cf)%Z) (gz_bytes (msg_out_of_memory ++ [0])).
Proof.
  intros m Hmi. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.
Lemma empty_bytes : forall m, mem_inv psegs m -> bytes_at psegs m (symaddr (Symbols.Plain.Sec.s_rodata + 0x16a)%Z) (gz_bytes ([] ++ [0])).
Proof.
  intros m Hmi. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.


(** [GzReadContractsG.gzerror_stmtG]'s text at [hok]. *)
Definition gzerror_stmtH : Prop :=
  forall (f : option G) (file E : Z),
  hok f ->
  gzc FGzerror f (gret gops (gzerror f)) (if E =? 0 then [] else [(E, E + 4)]) (fun _ => f)
    (fun c s m sp a0 a1 _ _ _ _ _ _ => atf f file s m a0 /\ a1 = wz E
                               /\ (E <> 0 -> client c s sp E 4 /\ exists v, rw_cells psegs m E [C4 v]))
    (fun r s' m' a0' =>
       gzh s' m' file f
       /\ match snd r with
          | Some e => E <> 0 -> rw_cells psegs m' E [C4 (gzw e)]
          | None => E <> 0 -> exists v, rw_cells psegs m' E [C4 v]
          end
       /\ match fst r with
          | None => a0' = wz 0
          | Some bs => exists P, a0' = wz P /\ bytes_at psegs m' P (gz_bytes (bs ++ [0]))
          end).

(** gzerror at [hok] (PLeafG's [gzerror_okG], the same proof). *)
Theorem gzerror_okH : gzerror_stmtH.
Proof.
  unfold gzerror_stmtH, gz_contract, call_contract. intros f file E Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv [[Hf Ha0] [Ha1 HE]] Hlo Hsp Hfc.
  rewrite gret_mret. apply implM_ret. subst a0 a1. unfold gzio_pc.
  destruct f as [g|].
  - pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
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
      by (intros p bs Em; exact (msg_addr_pos g p bs Hrng Em)).
    destruct (g_msg g) as [[p bs]|] eqn:Emsg;
      unfold msg_addr in Hhead; rewrite Emsg in Hhead;
      [pose proof (Hmp p bs eq_refl) as Hpp|];
      (destruct (Z.eq_dec E 0) as [HE0|HE0];
       [ subst E
       | destruct (HE HE0) as (Hcl & v & HEc);
         pose proof (client_sep c s m _ sp tp lo E 4 Henv Hcl) as Hsep; cbn [owned gz_allocs fp_of map] in Hsep; apply Forall_inv in Hsep; cbn [fst snd] in Hsep; rewrite <- Hfile in Hsep; unfold GZ_STATE_SIZE in Hsep;
         pose proof HEc as [[_ [HEa [HEb _]]] _]; cbn in HEb;
         pose proof (munch_refl [(E, E + 4)] m) as MU; pose proof (wmono_refl psegs m) as WM ]).
    all: zstep; br K; zstep; rewrite sx32_wz by lia; zstep; zstep; zstep; brf K2;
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
    all: zstep; rewrite sx32_wz by lia.
    all: zstep; (lazymatch goal with MU : munch _ _ _ |- _ => br KE; zstep | _ => if_lit end).
    all: zstep; zstep; brf Ke.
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
    all: lazymatch goal with
         | Ke : g_err _ mod _ = _ |- _ =>
             assert (Ee : g_err g = -4) by lia; rewrite Ee;
             exists (symaddr (Symbols.Plain.Sec.s_rodata + 0x4cf)%Z); split; [reflexivity| apply oom_bytes; exact Hmi]
         | Ke : g_err _ mod _ <> _ |- _ =>
             replace (g_err g =? Z_MEM_ERROR) with false
               by (symmetry; apply Z.eqb_neq; intros Ee; apply Ke; rewrite Ee; reflexivity);
             lazymatch goal with
             | Hpp : 0 < addr ?p < _ |- _ =>
                 exists (addr p); split; [reflexivity|];
                 first [ exact (gzf_msg_bytes _ _ _ _ _ _ Hgzf' Emsg)
                       | exact (gzf_msg_bytes _ _ _ _ _ _ Hf0 Emsg) ]
             | _ => exists (symaddr (Symbols.Plain.Sec.s_rodata + 0x16a)%Z); split; [reflexivity| apply empty_bytes; exact Hmi]
             end
         end.
  - destruct Hf as [Hfile _]. cbn in Hfile. subst file.
    zstep. if_lit. zstep.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv|]. split; [apply frame_refl|]. split; [apply keeps_nil|].
    split; [split; [reflexivity| intros g' Eg; discriminate]|]. cbn. split; [intros HE0; destruct (HE HE0) as (_ & v & HEc); exists v; exact HEc| reflexivity].
Qed.

End Leaf.
