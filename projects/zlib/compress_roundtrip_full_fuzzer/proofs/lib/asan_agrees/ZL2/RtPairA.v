(** * ZL2.RtPairA — road (A) part A4 (         ,           ;           s1, condition 1): the STATEMENT of the
      P-vs-A model equivalence, written first, for        's gate. DRAFT r3 (r0          gated       ; r1         
      gated        = granted runs + the laws' budget; r2          = r1 with [1 <= n]; r3 = the same traces UNTIL a
      memory request with no granted answer, with no budget in the laws, below). NEW. Proofs: ZL2.RtPairADrv.

    The plain top (ZL2W.AsmTopRt131.zlib2_rt_top_131) says the plain binary refines
    [main_model io raw_malloc raw_free pstage alloc_init (run_g (rt_prog_s cu u2win fuel)) alloc_count argv]: musl's
    mallocng in the model.  The ASan top (A5,       ) says the ASan binary refines the same program at ASan's
    allocator (A1,               ).  This file states that the two programs, from related states, have the SAME
    observable traces: the same reads, writes and exit, with every memory request (brk / mmap / munmap / mprotect)
    silent on both sides.

    The statement is GENERIC in the allocator pair, so it does not wait for A1's text:
    - [rt_alloc]: the four allocator entry points the program calls (the driver's / target_run's malloc and free, the
      harness's malloc and free); [alP] is the plain one (Prog.raw_malloc / raw_free, RtMSpec.g_malloc_s / g_free_s);
    - [reff_g] / [rzc_g] / [rt_prog_g] / [rt_main_g]: RtMSpec's effect record, zlib calls and program, and Driver_iface's
      main program, with the allocator as a parameter.  [rzc_g_P] / [rt_main_g_P] check, by [eq_refl], that at [alP]
      they ARE the plain top's terms (so the generic text is RtMSpec's, word for word).  A1 can define its ASan program
      as [rt_prog_g alA] (or check its generated twin against it by [eq_refl]);
    - [alloc_laws Phi H al]: what A4 needs of one side's allocator, with [H X] that side's heap invariant over its live
      blocks [X] (block, size): malloc of [1 <= n <= 2^30] is SILENT (every granted path ends with a block and no
      event, no path exits, and some path exists or the tree stops at once at a memory request with no granted answer;
      nothing observable moves: the stdout buffer and every model part but the address space), free likewise, and [H]
      survives a permutation, a stdout update and the program's observable nodes.  [Phi] is that side's node
      condition (safety);
    - [rsim] / [ttrace]: ZL2.RtPairSim's two-sided simulation and lps's trace set at Lib/NodesRt's [nstep_rt] (the node
      relation the round-trip tops are proved at) and Lib/Nodes' [nexit].

    THE TWO STATEMENTS:
    - [rt_pairA_stmt]: for any two allocators with their laws, the two main programs are [rsim]-related, from states
      whose heaps hold no harness block and whose stdout buffer and non-address-space model parts agree, to equal exit
      codes with those parts equal again;
    - [rt_pairA_traces_stmt]: the whole programs (main, then exit_model's flush and exit) have the SAME [ttrace] set
      up to a stop at a memory request with no granted answer (r3, below), for every pair of such states at which
      each tree keeps its own side's [Phi] ([tglob]).
    r1 (                , after the   's        correction): both are over [nstep_ok], lps's node relation on the RUNS
    WHERE EVERY MEMORY REQUEST IS GRANTED. lps keeps an -ENOMEM answer open at every allocation, so r0's reading (a
    no-refusal condition inside each side's [Phi], at every reachable node) could never hold and would have made the
    trace statement vacuous. Granted runs are where the two binaries can agree at all: on a refused one the plain
    model prints "cli: out of memory" and exits 2, and the ASan model takes the abort leaf. [Phi] is now only each
    side's own node condition (safety). The allocator laws gain a live-bytes budget ([hsum X + n <= PAIR_BUDGET],
    2^31, above the program's peak, which the proof carries), so that a granted answer EXISTS for every request.
    r2 (                , the   's        HM / HMk finding): the malloc laws start at [1 <= n]. At n = 0 the budget
    never binds (hsum adds 0), so r1's laws asked malloc(0) to succeed forever from [H []], which no finite heap does.
    Every call site here asks for at least 1 byte: the harness's malloc maps 0 to 1, deflate's five blocks are each
    at least 1, target_run skips its malloc at an empty payload, and the driver asks for 65536 and then twice that.
    r3 (                ,                 ): r2's budget (forced success up to 2^31 live bytes) is met by no real
    heap, and a smaller one would cap the inputs ("every file size",       11-07). Without a budget, plain EQUALITY of
    the granted runs' traces is false: a run stops where a memory request has no granted answer, and the ASan build
    needs more memory, so on a large enough input its run stops at a malloc where the plain run goes on. The true
    statement, kept here at every input length: the same traces UNTIL either side makes a memory request with no
    granted answer. In ZL2.RtPairSim r3: [tstuck] (a path that ends at such a request, [sdead]: a brk / mmap / munmap /
    mprotect node with no [nstep_ok] answer), [tcut] (a trace with such a prefix), [rsim] matching each complete path
    of one side by one of the other OR a [tcut] of the other, [STOT]'s existence clause "a path exists, or the tree
    stops at once". The laws lose the budget premise (unit-d's RtHeapInst.raw_malloc_granted has this form); the
    trace statement's two inclusions each allow the other side's [tcut]. A cut point must be a request with NO
    granted answer, so a run that is granted throughout is compared to the end (the      's planted negative:
    two programs that differ in the exit code before any memory request falsify the conclusion).

    NOT here (named, for the assembly A5): the two allocators' laws (P: unit-d's granted-run law,
    RtHeapInst.raw_malloc_granted; A: A1's family under its own [Phi]), the [tglob] facts, the related states at main,
    and the WITNESS (a concrete input on which both runs are granted to the end; BUD_A and Lib/BudgetUnrefused). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes Decode Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Target Driver Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateState Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop asan_agrees.ZL2.DhRt asan_agrees.ZL2.D4dLoop asan_agrees.ZL2.D5Compress2 asan_agrees.ZL2.I3Init asan_agrees.ZL2.I4bRun plain_halts.ZL2.RtMProg asan_agrees.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require D4d14 RtDeflate14.   (* [14] as RtMSpec *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtPairSim.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module DR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt expanded *)
Module TR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.
(* kitfix4 alias stage: Module ZI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Zlib_iface expanded *)

Section PairA.
Context {CE__ : Ceiling}.
Local Notation St := Prog.PState.
Local Notation MP := (@Monad.M St).
Import Monad.
Local Open Scope mspec_scope.
Local Notation ret := Monad.mret.

(** ** 1. The allocator pair *)

Record rt_alloc : Type := mkAlloc {
  (** the driver's and target_run's malloc / free (Prog.raw_malloc / raw_free's place) *)
  al_dm : Z -> MP (option Prog.bptr);
  al_df : Prog.bptr -> MP unit;
  (** the harness's malloc / free (RtMSpec.g_malloc_s / g_free_s's place) *)
  al_gm : Z -> MP (option gptr);
  al_gf : gptr -> MP unit
}.

Definition alP : rt_alloc := mkAlloc Prog.raw_malloc Prog.raw_free g_malloc_s g_free_s.

(** ** 2. The program, generic in the allocator (RtMSpec's and Driver_iface's text, the allocator a parameter) *)

Section Gen.
Variable al : rt_alloc.

Definition reff_g : rt_eff MP gptr :=
  mkEff MP gptr (fun _ a => ret a) (fun _ _ m f => Monad.mbind m f) (fun _ => Monad.munr) (fun _ => Monad.munr)
        (al_gm al) (al_gf al) s_open s_read s_close s_fstat s_getcwd.

Definition zalloc_g (n : Z) : MP gptr :=
  p <- al_gm al (if n =? 0 then 1 else n) ;;
  match p with Some q => ret q | None => Monad.munr end.

Definition zcalloc_g (n : Z) : MP (option gptr) := al_gm al n.

Definition try_free_g (p : option gptr) : MP unit := match p with Some q => al_gf al q | None => ret tt end.

Definition dalloc_g (wb ml : Z) : MP dblk :=
  let '(n0, n1, n2, n3, n4) := dsizes wb ml in
  b0 <- zalloc_g n0 ;; b1 <- zalloc_g n1 ;; b2 <- zalloc_g n2 ;; b3 <- zalloc_g n3 ;; b4 <- zalloc_g n4 ;;
  ret (b0, b1, b2, b3, b4).

Definition dfree_g (b : dblk) : MP unit :=
  let '(b0, b1, b2, b3, b4) := b in
  al_gf al b4 ;;; al_gf al b3 ;;; al_gf al b2 ;;; al_gf al b1 ;;; al_gf al b0.

Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

Definition rzc_g : rt_zc MP gptr :=
  mkZc MP gptr (option dblk * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.DSt) (istate gptr)
    (* deflateInit2 *)
    (fun lv wb ml stg =>
       let r := rt_dinit lv wb ml stg in
       if fst r =? RZ_OK then b <- dalloc_g wb ml ;; ret (RZ_OK, (Some b, snd r))
       else ret (fst r, (None, snd r)))
    (* deflate *)
    (fun st inb room fl =>
       (* [14] zlib 1.4 (              ): the deflate call is RtMSpec.rzc_spec's 1.4 one, so rzc_g_P stays a
          conversion (with the 1.3.1 rt_dcall here, its exact eq_refl unfolds both deflate models and times out) *)
       let '(rc, s', used, outb) := D4d14.rt_dcall14 RtDeflate14.deflate (snd st) inb room fl in ret (rc, (fst st, s'), used, outb))
    (* deflateEnd *)
    (fun st => (match fst st with Some b => dfree_g b | None => ret tt end) ;;; ret (rt_dend (snd st)))
    (fun st => rt_dtin (snd st)) (fun st => rt_dtout (snd st))
    (* inflateInit2 *)
    (fun iwb =>
       p <- zalloc_g SIZEOF_inflate_state ;; j <- Monad.mpick SIZEOF_inflate_state ;;
       if iwb_okb iwb then ret (RZ_OK, iW j p iwb)
       else al_gf al p ;;; ret (-2, iW j p iwb))
    (* inflate *)
    (fun i inb ao fl =>
       match iask i inb ao fl with
       | Some n => w <- zalloc_g n ;; wj <- Monad.mpick n ;; ret (ic_at i inb ao (Some (w, wj)) fl)
       | None => ret (ic_at i inb ao None fl)
       end)
    (* inflateEnd *)
    (fun i => try_free_g (ii_w i) ;;; al_gf al (ii_s i) ;;; ret RZ_OK)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI.IRealS.i_tin gptr) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI.IRealS.i_tout gptr)
    rt_cbound
    (* compress2 *)
    (fun src room lv =>
       if negb (lv =? -1) && ((lv <? 0) || (9 <? lv)) then ret (rt_compress2 src room lv) else
       b0 <- zcalloc_g SIZEOF_deflate_state ;;
       match b0 with
       | None => ret (-4, [])
       | Some p0 =>
           let '(_, n1, n2, n3, n4) := dsizes 15 8 in
           b1 <- zcalloc_g n1 ;; b2 <- zcalloc_g n2 ;; b3 <- zcalloc_g n3 ;; b4 <- zcalloc_g n4 ;;
           match b1, b2, b3, b4 with
           | Some p1, Some p2, Some p3, Some p4 => dfree_g (p0, p1, p2, p3, p4) ;;; ret (rt_compress2 src room lv)
           | _, _, _, _ => try_free_g b4 ;;; try_free_g b3 ;;; try_free_g b2 ;;; try_free_g b1 ;;; al_gf al p0 ;;;
                           ret (-4, [])
           end
       end)
    (* uncompress2 *)
    (fun src room =>
       s0 <- zcalloc_g SIZEOF_inflate_state ;;
       match s0 with
       | None => ret (-4, [], 0)
       | Some ps =>
           if u2win src room then
             w <- zcalloc_g 32768 ;;
             match w with
             | Some pw => al_gf al pw ;;; al_gf al ps ;;; ret (cu src room)
             | None => al_gf al ps ;;; ret (-4, [], 0)
             end
           else al_gf al ps ;;; ret (cu src room)
       end).

Definition rt_prog_g (fuel : nat) (d : list Z) : MP Z := rt_fuzz_one reff_g rzc_g fuel d.

(** Driver_iface's main program (rmain_stmt's model term) at this allocator, the read buffer [stage] and fuel *)
Definition rt_main_g (stage : Z) (fuel : nat) (argv : list (list Z)) : MP Z :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.main_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io (al_dm al) (al_df al) stage Prog.alloc_init
    (fun cfg payload =>
       TR.target_run_g (Target.ops (al_dm al) (al_df al) Prog.ps_so Prog.set_so_ps) (rt_prog_g fuel) payload [cfg])
    Prog.alloc_count argv.

(** the whole program from main: main, then cli's exit (stdout's flush, exit) *)
Definition rt_whole_g (stage : Z) (fuel : nat) (argv : list (list Z)) : MP Empty_set :=
  code <- rt_main_g stage fuel argv ;; Driver.exit_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io code.
End Gen.

(** the generic text at the plain allocator IS the plain top's (by conversion) *)
Example rzc_g_P : forall cu u2win, rzc_g alP cu u2win = rzc_spec cu u2win.
Proof. intros. exact eq_refl. Qed.

Example rt_prog_g_P : forall cu u2win fuel d, rt_prog_g alP cu u2win fuel d = rt_prog_s cu u2win fuel d.
Proof. intros. exact eq_refl. Qed.

Example rt_main_g_P : forall cu u2win fuel argv,
  rt_main_g alP cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.pstage fuel argv
  = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.main_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io Prog.raw_malloc Prog.raw_free OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.pstage Prog.alloc_init
      (TR.run_g (rt_prog_s cu u2win fuel)) Prog.alloc_count argv.
Proof. intros. exact eq_refl. Qed.

(** ** 3. What is observable, and what one side's allocator must do *)

(** two models agree on everything but the address space ([m_vm]: the maps, brk, the lazy pages) *)
Definition obs_eq (mo1 mo2 : Model) : Prop :=
  m_fd mo1 = m_fd mo2 /\ m_io mo1 = m_io mo2 /\ m_fsys mo1 = m_fsys mo2 /\ m_proc mo1 = m_proc mo2
  /\ m_lim mo1 = m_lim mo2 /\ m_time mo1 = m_time mo2.

(** the observable part of a state pair: the stdout buffer, and the model but its address space *)
Definition OBS (s1 : St) (mo1 : Model) (s2 : St) (mo2 : Model) : Prop := Prog.ps_so s1 = Prog.ps_so s2 /\ obs_eq mo1 mo2.

(** the nodes the program issues besides memory requests.          (          , DECIDE-        item (c)): the v6
    harness's file pass adds fstat and getcwd ([NFstat], [NGetcwd]); neither emits an event, and both builds get the
    same kernel answer, so they are observable nodes like open and close.  The 7706 driver main's open of the input
    file ([NOpenR], Lib/Nodes           h6a) is one for the same reason. *)
Definition obs_node (n : node) : Prop :=
  match n with
  | NWritev _ _ | NOpen _ | NRead _ _ _ | NClose _ | NIoctl _ _ | NFstat _ _ | NGetcwd _ _ | NOpenR _ => True
  | _ => False
  end.

(** r1: a memory request the kernel GRANTED (           lps keeps an -ENOMEM answer open at every allocation, as a
    real kernel may, so no premise can exclude refusals along every path; the comparison is over the runs where every
    memory request is granted). brk moved to the request (or was only queried); mmap / munmap / mprotect answered with
    no errno. Every other node is unrestricted. *)
Definition mem_granted (n : node) (rsp : resp) : Prop :=
  match n with
  | NBrk req => req = 0 \/ bv_unsigned (eff_ret rsp) = req
  | NMmap _ _ _ _ | NMunmap _ _ | NMprotect _ _ _ => errno_of (eff_ret rsp) = None
  | _ => True
  end.

(** lps's node relation on the runs where every memory request is granted *)
(*          (   , CALL C): at the v6 driver's open NOpenR the granted step is taken only where the open is SAFE
   (Lib/Nodes' nsafe: one of the two short names, or a free descriptor and a modeled resolution).  The J lift's open
   (ZL2W/JLiftIo.H_openR) needs it on the step: a free descriptor cannot be a fact of MR, which every open keeps.
   At every other node the conjunct is mem_granted, as before.
              (team-lead     (a) /     section 4): the same guard at the harness's stream open NOpen (the J lift
   ZL2W/JLiftIoN.JM_node_openN takes it, DiagIoJF.H_open) and at NFstat (Lib/Nodes' nsafe = fstat_safe: an open
   descriptor with a usable stat pin, which the fstat J lift needs on the step). *)
(*            (team-lead     section 1 /     item 1, JK5g): the NOpen arm is Lib/NodesRt's [nsafe_rt (NOpen p)], which
   is Lib/Nodes' [nsafe] below PATH_MAX and True at a long name (the fact the users hold: tsafe nstep_rt nsafe_rt).
   Under JK4's [nsafe] arm a long name had no nstep_ok step, although the harness's file pass opens such names (the
   kernel refuses them: -ENAMETOOLONG, or the injected -ENOMEM).  ZL2W/JLiftIoN.JM_node_openN takes any guard G with
   G_short, so the long refusal steps there (JLiftIoN's nsafe_rt_open_tr / _dec / _short). *)
Definition nstep_ok (n : node) (mo : Model) (rsp : resp) (mo' : Model) (evs : list event) : Prop :=
  nstep_rt n mo rsp mo' evs /\ match n with NOpenR p => nsafe (NOpenR p) mo | NOpen p => nsafe_rt (NOpen p) mo
                            | NFstat fd sb => nsafe (NFstat fd sb) mo | _ => mem_granted n rsp end.

(**          (   ): the guard's two facts the users need.  A granted step is still granted in mem_granted's sense
    (NOpenR's mem_granted is True), and the guard moves between two models that agree on all but the address space *)
Lemma nstep_ok_granted : forall n mo rsp mo' evs, nstep_ok n mo rsp mo' evs -> mem_granted n rsp.
Proof. intros n mo rsp mo' evs [_ H]. destruct n; first [exact H | exact I]. Qed.

Lemma ok_guard_obs : forall n mo1 mo2 rsp, obs_eq mo1 mo2 ->
  (match n with NOpenR p => nsafe (NOpenR p) mo1 | NOpen p => nsafe_rt (NOpen p) mo1
              | NFstat fd sb => nsafe (NFstat fd sb) mo1 | _ => mem_granted n rsp end) ->
  (match n with NOpenR p => nsafe (NOpenR p) mo2 | NOpen p => nsafe_rt (NOpen p) mo2
              | NFstat fd sb => nsafe (NFstat fd sb) mo2 | _ => mem_granted n rsp end).
Proof.
  intros n mo1 mo2 rsp (Efd & Eio & Efs & Epr & Eli & Etm) H. destruct n; try exact H.
  (*           : three guarded arms now (NOpen, NFstat, NOpenR), each read off the model but its address space *)
  all: destruct mo1 as [fd1 vm1 io1 fs1 pr1 li1 tm1], mo2 as [fd2 vm2 io2 fs2 pr2 li2 tm2];
    cbn [m_fd m_io m_fsys m_proc m_lim m_time] in Efd, Eio, Efs, Epr, Eli, Etm; subst fd2 io2 fs2 pr2 li2 tm2; exact H.
Qed.

(** a SILENT step of one side: under [Phi] along its tree, every granted path ends [Ok] in [Q] with no event and no
    exit, the stdout buffer and every model part but the address space are unchanged, and either some granted path
    exists or the tree stops at once at a memory request that has no granted answer (r3: [STOT]'s last clause) *)
Definition sspec {A} (Phi : node -> Model -> Prop) (P : St -> Model -> Prop) (m : MP A) (Q : A -> St -> Model -> Prop)
    : Prop :=
  forall s mo, P s mo -> tglob nstep_ok Phi (m s) mo ->
    STOT nstep_ok nexit (m s) mo (fun a s' mo' => Q a s' mo' /\ Prog.ps_so s' = Prog.ps_so s /\ obs_eq mo mo').

(** the largest request the program makes is below 2^30 (the driver's 2^29 buffer, compressBound(2^28), the path) *)
Definition PAIR_NMAX : Z := 2 ^ 30.

(** r3: the laws take no budget. A malloc on a granted run answers a fresh block; where the kernel has no granted
    answer the run stops (sspec's last clause), and the trace statement below allows for that stop. *)
Record alloc_laws (Phi : node -> Model -> Prop) (H : list (Prog.bptr * Z) -> St -> Model -> Prop) (al : rt_alloc)
    : Prop := {
  law_dm : forall X n, 1 <= n <= PAIR_NMAX ->
    sspec Phi (H X) (al_dm al n) (fun r s mo => exists b, r = Some b /\ H ((b, n) :: X) s mo);
  law_df : forall X b n, sspec Phi (H ((b, n) :: X)) (al_df al b) (fun _ => H X);
  law_gm : forall X n, 1 <= n <= PAIR_NMAX ->
    sspec Phi (H X) (al_gm al n) (fun r s mo => exists p, r = Some p /\ H ((fst p, n) :: X) s mo);
  law_gf : forall X p n, sspec Phi (H ((fst p, n) :: X)) (al_gf al p) (fun _ => H X);
  law_perm : forall X Y s mo, Permutation X Y -> H X s mo -> H Y s mo;
  law_so : forall X s mo so, H X s mo -> H X (Prog.set_so_ps so s) mo;
  law_obs : forall X s mo n rsp mo' evs, H X s mo -> obs_node n -> Phi n mo -> nstep_ok n mo rsp mo' evs -> H X s mo'
}.

(** ** 4. THE STATEMENTS *)

(** the two main programs are lockstep-equivalent *)
Definition rt_pairA_stmt : Prop :=
  forall (PhiP PhiA : node -> Model -> Prop) (HP HA : list (Prog.bptr * Z) -> St -> Model -> Prop)
         (alP' alA : rt_alloc),
    alloc_laws PhiP HP alP' -> alloc_laws PhiA HA alA ->
    forall cu u2win (stageP stageA : Z) (fuel : nat) (argv : list (list Z)),
      rsim nstep_ok nstep_ok nexit nexit PhiP PhiA
        (fun s1 mo1 s2 mo2 => HP [] s1 mo1 /\ HA [] s2 mo2 /\ OBS s1 mo1 s2 mo2)
        (rt_main_g alP' cu u2win stageP fuel argv) (rt_main_g alA cu u2win stageA fuel argv)
        (fun c1 c2 s1 mo1 s2 mo2 => c1 = c2 /\ OBS s1 mo1 s2 mo2).

(** the same reads, writes and exit, until either side makes a memory request with no granted answer: every complete
    trace of one whole program (main, then exit_model) is a trace of the other, or the other's run, after a prefix of
    it, stops at a memory request with no granted answer ([tcut]); both ways *)
Definition rt_pairA_traces_stmt : Prop :=
  forall (PhiP PhiA : node -> Model -> Prop) (HP HA : list (Prog.bptr * Z) -> St -> Model -> Prop)
         (alP' alA : rt_alloc),
    alloc_laws PhiP HP alP' -> alloc_laws PhiA HA alA ->
    forall cu u2win (stageP stageA : Z) (fuel : nat) (argv : list (list Z)) (s1 s2 : St) (mo1 mo2 : Model),
      HP [] s1 mo1 -> HA [] s2 mo2 -> OBS s1 mo1 s2 mo2 ->
      tglob nstep_ok PhiP (rt_whole_g alP' cu u2win stageP fuel argv s1) mo1 ->
      tglob nstep_ok PhiA (rt_whole_g alA cu u2win stageA fuel argv s2) mo2 ->
      forall tr,
        (ttrace nstep_ok nexit (rt_whole_g alP' cu u2win stageP fuel argv s1) mo1 tr ->
           ttrace nstep_ok nexit (rt_whole_g alA cu u2win stageA fuel argv s2) mo2 tr
           \/ tcut nstep_ok (rt_whole_g alA cu u2win stageA fuel argv s2) mo2 tr)
        /\ (ttrace nstep_ok nexit (rt_whole_g alA cu u2win stageA fuel argv s2) mo2 tr ->
           ttrace nstep_ok nexit (rt_whole_g alP' cu u2win stageP fuel argv s1) mo1 tr
           \/ tcut nstep_ok (rt_whole_g alP' cu u2win stageP fuel argv s1) mo1 tr).

End PairA.
