(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes NodesEvs Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Sim MPaths STree Malloc Stdio PState Driver Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require PTotal.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import ReadFrame ReadOpen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Section Loop.
Context {rc : runConstT}.
Variable rs : Z.
Variable F : Fs.Fs.
Variable P : Fs.ino -> Prop.

Definition fbytes (p : Fs.ino) : list Z := map bv_unsigned (Fs.fs_ino_data F p).

Definition RINV (fd : Z) (st : rd_st (ptr:=bptr)) (mo : Model) : Prop :=
  m_fs mo = F /\ 0 < rd_cap st <= 2 * MAX_INPUT /\ zlength (rd_content st) <= rd_cap st /\
  forall p off, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile p off) ->
    P p /\ bv_unsigned off = Z.of_nat (length (rd_content st))
    /\ rd_content st = firstn (length (rd_content st)) (fbytes p).

Definition loop_out (r : rd_result (ptr:=bptr)) : Prop :=
  match r with RdDone _ c => exists p, P p /\ c = fbytes p | RdExit => True end.

#[local] Abbreviation BODY fd path := (read_loop_body (St:=PState) Prog.io raw_malloc raw_free rs fd path).

 
Lemma tpath_seq_ret : forall {A B} (m : Monad.M PState A) (b : B) s mo tr x s' mo',
  tpath nstep (mbind m (fun _ => mret b) s) mo tr (Ok (x, s')) mo' -> x = b.
Proof.
  intros A B m b s mo tr x s' mo' Hp.
  apply tpath_mbind_any in Hp as [[_ E]|(tr1 & a & s1 & mo1 & tr2 & _ & Hp & _)]; [discriminate E|].
  cbv beta in Hp. apply (tpath_mret (st:=nstep)) in Hp as (E & _ & _). injection E as -> _. reflexivity.
Qed.

 
Lemma grow_phase : forall (st : rd_st (ptr:=bptr)) s mo tr g s1 mo1,
  0 < rd_cap st <= 2 * MAX_INPUT -> zlength (rd_content st) <= rd_cap st ->
  let G := (if zlength (rd_content st) =? rd_cap st then
              if MAX_INPUT <=? rd_cap st then io_diag Prog.io DTooBig ;;; mret None
              else (nb <- raw_malloc (rd_cap st * 2) ;;
                    match nb with
                    | None => io_diag Prog.io DOom ;;; mret None
                    | Some nb' => raw_free (rd_buf st) ;;; mret (Some (mkRd nb' (rd_cap st * 2) (rd_content st)))
                    end)
            else mret (Some st)) in
  tsafe nstep nsafe (G s) mo -> tpath nstep (G s) mo tr (Ok (g, s1)) mo1 ->
  match g with
  | None => True
  | Some st1 => rd_content st1 = rd_content st /\ 0 < rd_cap st1 <= 2 * MAX_INPUT
                /\ zlength (rd_content st1) < rd_cap st1 /\ m_fds mo1 = m_fds mo /\ m_fsys mo1 = m_fsys mo
  end.
Proof.
  intros st s mo tr g s1 mo1 Hcap Hlen. cbv zeta.
  destruct (Z.eqb_spec (zlength (rd_content st)) (rd_cap st)) as [Heq|Hne].
  - destruct (Z.leb_spec MAX_INPUT (rd_cap st)) as [Hmax|Hmax]; intros HS Hp.
    + rewrite (tpath_seq_ret _ _ _ _ _ _ _ _ Hp). exact I.
    + unfold mbind in HS. apply tsafe_ebind in HS as [HS1 HS2].
      apply tpath_mbind_any in Hp as [[_ E]|(tr1 & nb & sa & moa & tr2 & Hp1 & Hp2 & _)]; [discriminate E|].
      pose proof (PTotal.vm_only_tables _ _ (raw_malloc_frame _ _ _ _ _ _ HS1 Hp1)) as [Fa1 Fa2].
      specialize (HS2 _ _ _ Hp1). cbv beta in HS2. cbn [fst snd] in HS2.
      destruct nb as [nb'|].
      * unfold mbind in HS2. apply tsafe_ebind in HS2 as [HS3 _].
        apply tpath_mbind_any in Hp2 as [[_ E]|(tr3 & u & sb & mob & tr4 & Hp3 & Hp4 & _)]; [discriminate E|].
        pose proof (PTotal.vm_only_tables _ _ (raw_free_frame _ _ _ _ _ _ HS3 Hp3)) as [Fb1 Fb2].
        cbv beta in Hp4. apply (tpath_mret (st:=nstep)) in Hp4 as (E & -> & _). injection E as -> _. cbn [rd_content rd_cap].
        split; [reflexivity|]. unfold MAX_INPUT in *. repeat split; try lia; congruence.
      * rewrite (tpath_seq_ret _ _ _ _ _ _ _ _ Hp2). exact I.
  - intros HS Hp. apply (tpath_mret (st:=nstep)) in Hp as (E & -> & _). injection E as -> _. repeat split; try lia; reflexivity.
Qed.
End Loop.
