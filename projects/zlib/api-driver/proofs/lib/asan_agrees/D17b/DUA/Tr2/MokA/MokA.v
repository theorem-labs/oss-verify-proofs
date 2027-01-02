(*           (side-2         ,           item 1 /        item 2; DRAFT r1           , statements only, DEV; r1 =
   PhiA gains StepB.NF and noNR for J3, g-residue       ;             's FIT         fstepS2 becomes AProto.fstepS once
             's NodesA DONTNEED REPLACE lays, since implF and tsafeA2 must step by one relation): THE
   STATEMENTS of the ASan top's model-side safety at ONE START, in             's AsanTopDefs terms (t_start / demat;
   note       ), for J1 (AsanTopI's TSAFE_A / FP_J / MAT_A0 / MINV_A) and J3 (g-residue's side-2 tglob, G2A).
   - [fstepS2] / [alw_stepA]: the footprint and allowed-set steps of note mok-step0 item 4 - a madvise(DONTNEED) may
     give back the range it releases (lps drops those pages' materialization, NodesA.madvise_dontneed_next_MX); every
     other node steps as AProto.fstepS / ITreeAU2.alw_le.
   - [tsafeA2]: ITreeAU2.tsafeA at those steps, as LibA/TsafeQA.tsafeQ with no post.
   - [mok_startA]: the three start facts J1 asks at the same RNG0 / A0 (                    item 3).
   - [MOK_A]: one start's MODEL-OK. [ROOM_A]: one start's room (          item 2), in tglob form for J3.
   Proofs: LibA/ITreeAU2s.v (tsafeA2 -> srealizes), DUA/MokA/{MokInvA, AllocSafeA, HighWaterA, MokStartA, MokTopA}.v. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.   (*             + StackLayout (ed_top) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem ITree Nodes RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require RSim AsanCtrl StepB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 MmXfer NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_j2pBase A_j2pMain AsanTopDefs.
Import ListNotations.
Open Scope Z_scope.

(** a footprint item (b, j) outside the page-rounded range [addr, addr + len) - NodesA.fstepA's NMunmap form *)
Definition fp_outside (addr len b : Z) (j : nat) : Prop :=
  b + Z.of_nat j <= bv_unsigned (Z_to_bv 64 addr) \/
  bv_unsigned (Z_to_bv 64 addr) + page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) <= b.

(** a page outside that range *)
Definition pg_outside (addr len : Z) (p : word) : Prop :=   (* r6 (                 ): lps's page_outside_range form *)
  bv_unsigned p < bv_unsigned (Z_to_bv 64 addr) \/
  bv_unsigned (Z_to_bv 64 addr) + page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) <= bv_unsigned p.

(** the footprint step: AProto.fstepS, except that a DONTNEED keeps only what lies outside its range *)
Definition fstepS2 (n : node) (rsp : resp) (R R' : footprint) : Prop :=
  match n with
  | NMadvise addr len adv =>
      if adv =? AsanCtrl.MADV_DONTNEED then forall b j, R b j -> fp_outside addr len b j -> R' b j
      else AProto.fstepS n rsp R R'
  | _ => AProto.fstepS n rsp R R'
  end.

(** the allowed set's step: ITreeAU2.alw_le, except that a DONTNEED keeps only the pages outside its range *)
Definition alw_stepA (n : node) (rsp : resp) (A A' : alw) : Prop :=
  match n with
  | NMadvise addr len adv =>
      (* r4 (                 ): only a DONTNEED that SUCCEEDED (answer 0) gives pages back; a refused one keeps them *)
      if (adv =? AsanCtrl.MADV_DONTNEED) && (bv_unsigned (eff_ret rsp) =? 0)
      then forall p, A p -> pg_outside addr len p -> A' p else alw_le A A'
  | _ => alw_le A A'
  end.

(** tsafeA at those steps *)
Definition tsafeA2 (NMAX : nat) {R} (RNG : footprint) (A : alw) (t : itree node R) (mo : Model) : Prop :=
  @tsafeQ node nstepA (nsafeA NMAX) fstepS2 alw_stepA (acct_ok NMAX) R RNG A t mo (fun _ _ _ _ => True).

(** room at a node: a mapping that reserves memory fits under the limit with NMAX pages to spare *)
Definition roomA (NMAX : nat) (n : node) (mo : Model) : Prop :=
  match n with
  | NMmap addr len prot flags =>
      mmap_noreserve_b (Z_to_bv 64 flags) = true \/
      nonlazy_bytes mo + page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) + Z.of_nat NMAX * page_size
        <= vm_limit (m_vmmaps mo)
  | _ => True
  end.

(** r1 (g-residue        item 3): main maps no NORESERVE range (AsanCtrl.v:271 / 295 / 346 / 356 are F_FIXED / F_ANON) *)
Definition noNR (n : node) : Prop :=
  match n with
  | NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false
  | _ => True
  end.

(** r1: J3's side-2 Phi (g-residue's PhiNR PhiPA: minv (strip mo) - from minvA -, not halted, nsafe - from nsafeA -,
    StepB.NF, noNR) plus nsafeA's slack and the room *)
Definition PhiA (NMAX : nat) (n : node) (mo : Model) : Prop :=
  minvA mo /\ m_halted mo = None /\ nsafeA NMAX n mo /\ StepB.NF n mo /\ noNR n /\ roomA NMAX n mo.

Section MokA.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  Local Notation usp := (bv_unsigned (en_sp en)).
  Local Notation LL := (AsanTopDefs.L_start en V).
  Local Notation T0 := (AsanTopDefs.t_start en inp V).

  (** J1's three start facts at RNG0 / A0 (AsanTopI's FP_J, MAT_A0, MINV_A) *)
  Definition mok_startA (RNG0 : footprint) (A0 : alw) : Prop :=
    A_j2pMain.j2p_fp RNG0 usp LL (in_argv inp) (in_envp inp) (ed_top (en_draw en)) (in_execfn inp)
    /\ (forall p, In p (m_vm_materialized mo) -> A0 p)
    /\ minvA (AsanTopDefs.demat mo).

  (** ONE START's MODEL-OK *)
  Definition MOK_A : Prop :=
    A_j2pBase.j2at en inp w V m mo -> ATOP = usp - stack_max_size -> SECRET = entry_secret en ->
    valid_argv (in_argv inp) ->
    valid_input_either inp ->   (*                 item 1 (          ): the input's validity; lps         's minv
                                   needs EDir / cap / reader = true at main's entry, which only it gives *)
    target_alloc_limit <= vm_limit (m_vmmaps mo) ->   (* r3/r5: the ASan side's limit, as amain_atT's lower bound
                                                         (notes mok-limit / mok-recount;                    ) *)
    (*                       (K2): A_j2pStack's launch facts (launch_of_valid; AsanTopI has them), in place of
                 's HFIT: on the lps          block argv's strings sit under the stack top, which only the launch
       states (MainEntry.launch_bounds); FP_J's argv ranges end inside the stack's allowed interval *)
    valid_sp (en_sp en) -> valid_envp (in_envp inp) ->
    entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp ->
    exists (RNG0 : footprint) (A0 : alw) (NMAX : nat),
      mok_startA RNG0 A0 /\ tsafeA2 NMAX RNG0 A0 T0 (AsanTopDefs.demat mo).

  (** ONE START's room, for J3's side-2 tglob (g-residue's G2A): every node on every side-2 path finds minvA, not
      halted, nsafeA and room - so every allocator mapping is granted (alloc_forced's no-spurious-refusal) *)
  Definition ROOM_A : Prop :=
    A_j2pBase.j2at en inp w V m mo -> ATOP = usp - stack_max_size -> SECRET = entry_secret en ->
    valid_argv (in_argv inp) ->
    valid_input_either inp ->   (*                 item 1 (          ): the input's validity; lps         's minv
                                   needs EDir / cap / reader = true at main's entry, which only it gives *)
    target_alloc_limit <= vm_limit (m_vmmaps mo) ->   (* r3/r5 *)
    exists NMAX : nat, RSim.tglob nstepA (PhiA NMAX) T0 (AsanTopDefs.demat mo).
End MokA.
