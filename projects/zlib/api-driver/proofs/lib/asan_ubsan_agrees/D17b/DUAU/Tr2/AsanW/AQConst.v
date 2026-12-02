(*                           (                     ;                   ; a C-INST piece done early, closure of the C-MAIN M4
   relabel ARepQ): the AU twin                               = RELABEL (             ,                 relabel rule) of the placed
   ASan r2 text D17b/DUA/Tr2/AsanW/AQConst.v 865f6a2a (replay 0): 1 path rewrite, 8 AddrA. -> AddrAU. names (the runtime's
   asan instance / internal allocator / MFHooks objects). The 4 REVIEW-HEX lines are the two SIZES AIA_SIZE         and
   AIA_MAP1_LEN        , kept (    ), CHECKED ON AU:                  on the AU ELF gives internal_alloc_placeholder's symbol
   size        (       ), so AIA_SIZE = size - 16 exactly as the ASan note says; AIA_MAP1_LEN is a fixed part of that object
   (same object size). Nothing else changed. ASan provenance follows. *)
(*                        (                 , re-claimed      from          ;                C3; api r2         , ASan pin         ,
   lps         ): D17b/DUA/Tr2/AsanW/AQConst.v =          's relabel + repath base of the 11-15         D17b/AsanW/AQConst.v with TWO
   changes (                      caution;                  ): AIA_SIZE and AIA_MAP1_LEN are SIZES, kept as the 11-15 literals
           /         (the relabel had mapped them to code addresses). The other names are data addresses of the r2 image
   (_ZN6__asanL8instanceE + off, internal_alloc_placeholder (+ 8), internal_allocator_initialized, MFHooks + 8), as relabelled. *)
(* reloc14 35e21cdb13e2b32145d743225b8a9e0f *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.
Definition AQUAR_Q : Z := (AddrAU.d__ZN6__asanL8instanceE + 0x2d8).               (* [comment removed for export] *)
Definition AQ_MAX : Z := (AddrAU.d__ZN6__asanL8instanceE + 0x318).                (* [comment removed for export] *)
(* [comment removed for export] *)               (* [comment removed for export] *)
(* [comment removed for export] *)              (* [comment removed for export] *)
Definition AQ_MUTEX : Z := (AddrAU.d__ZN6__asanL8instanceE + 0x370).              (* [comment removed for export] *)
Definition AQ_GCACHE : Z := (AddrAU.d__ZN6__asanL8instanceE + 0x378).             (* [comment removed for export] *)
Definition aq_tcache (L : alayout) : Z := al_t L + 80.   (* [comment removed for export] *)

(* [comment removed for export] *)
Definition AIA_BASE : Z := AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE.              (* [comment removed for export] *)
Definition AIA_SIZE : Z := 0x81030.   (*             r2: a SIZE, not an address (relabel blind spot (b) had made it UnwindSlow + 0x188); the 11-15 literal kept,                    the placeholder's symbol size is        in both builds, AIA_SIZE = that - 16 *)
Definition AIA_MAP1 : Z := (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x8).              (* [comment removed for export] *)
Definition AIA_MAP1_LEN : Z := 0x40000.   (*             r2: a SIZE (the first-level byte map's bytes), not an address (relabel blind spot (b) had made it StackAddressDescription::Print + 0x470); the 11-15 literal kept,                   (same object size in both builds) *)
Definition AIA_FLAG : Z := AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE.              (* [comment removed for export] *)
Definition AFHOOK : Z := (AddrAU.d__ZN11__sanitizerL7MFHooksE + 0x8).                (* [comment removed for export] *)
End CANSEC1.

(* [comment removed for export] *)
Definition qsz (lst : Z) : Z := if lst =? 0 then 8 else 8192.
Arguments qsz : simpl never.
Lemma qsz_0 : qsz 0 = 8.
Proof. reflexivity. Qed.
Lemma qsz_eq0 : forall lst, lst = 0 -> qsz lst = 8.
Proof. intros lst ->. reflexivity. Qed.
Lemma qsz_nz : forall lst, lst <> 0 -> qsz lst = 8192.
Proof. intros lst H. unfold qsz. destruct (Z.eqb_spec lst 0); [contradiction| reflexivity]. Qed.
Lemma qsz_pos : forall lst, 0 < lst -> qsz lst = 8192.
Proof. intros lst H. apply qsz_nz. lia. Qed.
Lemma qsz_bound : forall lst, 8 <= qsz lst <= 8192.
Proof. intros lst. unfold qsz. destruct (lst =? 0); lia. Qed.
(* [comment removed for export] *)
Lemma qsz_int : forall lst, 0 <= lst -> lst < 18446744073709551616 ->
  exists z, 0 <= z <= 1 /\ qsz lst = 8 + 8184 * z /\ z <= lst /\ lst <= 18446744073709551616 * z.
Proof.
  intros lst H0 H1. unfold qsz. destruct (Z.eqb_spec lst 0) as [E|NE]; [exists 0| exists 1]; lia.
Qed.
