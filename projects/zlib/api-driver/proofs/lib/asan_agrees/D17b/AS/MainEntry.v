(*                        r2 edition (              rename map; claim               ) of tree T's D17b/AS/MainEntry.v md5               *)
(* reloc14 312a9c03b0171251d19fc6b877cf1902 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (s18) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnPcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import ShapeAlgU2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import SpinAlgU2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AsanAcct. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanAcctImages. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AxSymExec3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AxSymExec3Sound. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AxSymRun3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanPlanSound. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanPlanImages. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanInit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanStartup. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import StartupHS2Asan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanBoot. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import RegsEqv0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import SrzEqv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainFactsAsan.
(*                        the stage-2 hole states of the lps          start-up (AsanBoot         ,        's
   MainFactsAsan a66147e9) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanHoleStates AsanHSChains StartupHSAsanNf2 StartupHSAsanNt2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Arr.   (*           : Arr.u64s in auxv_cells *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require AgentLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanTailLift.   (*           :        's run-segment boot *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import AcctCore TopLevelGenU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_MainEntry () := KReplay.lz_vm "##6dI47Corelib4Init9Datatypes4bool00!sF<3nat!sE45Logic2or!s@;eq00K!sy@2!sEA1!u#=list00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees2AS:AxSymExec33AX24expr00C!srg6s_regsC;!srT4D17b2AS8AsanPlan2AP4a_ss!tfV!sr'=MainFactsAsan8!sH$hs2!sx^>StartupHS2Asan:HS_asan2_1K!yrA1C!y978eq_ind_rK!yW;!s~>!xq$2K!xqm!t:-7Numbers7BinNums1Z!sDB2!sD=8positive!sKI1!sKG3!umn3K4ELinuxProcessSemantics5Riscv5Instr5aluop01!tFn5!tFHmul!tFr2!x7@3!z/B!{OC2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(*            (    one home,           ): AMAIN / ARA / AGP are aliases of D17b/DUA/Tr2/Sp/A_mnPcA's, not second
   Definitions *)
Notation AMAIN := A_mnPcA.AMAIN (only parsing).
Notation ARA := A_mnPcA.ARA (only parsing).
Notation AGP := A_mnPcA.AGP (only parsing).
Notation ATP := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ATP (only parsing).
(*            (    one home): AIMG_LO / AIMG_HI / ATP are Tr2 ABase's, ASHOFF Spec.AsanEmbed's, KHIGH LibA.Shadow's *)
Notation AIMG_LO := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_LO (only parsing).
Notation AIMG_HI := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI (only parsing).
Notation ACEIL := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS.AsanCeil.alloc_ceiling (only parsing).    (* [comment removed for export] *)
Notation KHIGH := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH (only parsing).
Notation ASHOFF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF (only parsing).
Definition ABAND_LO : Z := 0x7fff7000.     (* [comment removed for export] *)
Definition ABAND_LEN : Z := 0x100000001000.
Definition V_VMBRK : nat := 452.           (* [comment removed for export] *)

(*                        the zero window below sp every valid lps          launch maps (                        
   A_STKW; AsanPlanCore.STKW); 11-15 used 8 MiB here *)
Definition A_STKW : Z := 6144000.
Lemma A_STKW_STKW : A_STKW = STKW. Proof. reflexivity. Qed.

Lemma asegs_ASEGS : ASEGS = asegs. Proof. reflexivity. Qed.
Lemma aph_APH : APH = a_phdrs. Proof. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Record amodel (V : nat -> Z) (sp : word) (fs : Fs.Fs) (cwd : Fs.path) (chan : bool) (mo : Model) : Prop := AMODEL {
  am_halted   : m_halted mo = None;
  am_fds      : m_fds mo = [(Z_to_bv 64 0, FdChannel (Z_to_bv 64 0)); (Z_to_bv 64 1, FdChannel (Z_to_bv 64 1));
                            (Z_to_bv 64 2, FdChannel (Z_to_bv 64 2))];
  am_fs       : m_fs mo = fs;
  (*           : the launch's vdso / vvar pair follows the image's reservations (cs_ok's co_res) *)
  am_reserved : exists rx : list (word * word),
                  vm_reserved (m_vmmaps mo) = segments_reserved asegs ++ rx
                  /\ Forall resx_ok rx /\ (length rx <= RESX_N)%nat /\ sum_sizes rx <= RESX_BYTES;
  am_limit    : AsanInit.LIMIT <= vm_limit (m_vmmaps mo);   (* [comment removed for export] *)
  am_brk      : vm_brk (m_vmmaps mo) = Z_to_bv 64 (V V_VMBRK);
  am_start_brk : bv_unsigned (vm_start_brk (m_vmmaps mo)) <= V V_VMBRK;
  (* [comment removed for export] *)
  am_top      : vm_init_sp (m_vmmaps mo) = sp;
  am_usp      : 0x7fff80000000 <= bv_unsigned sp /\ bv_unsigned sp <= 0x800000000000 /\ bv_unsigned sp mod 16 = 0;
  (* [comment removed for export] *)
  am_maps     : ledger_den V asan_ledger (vm_maps (m_vmmaps mo));
  am_kinds    : Forall (lentry_kind_ok V mo) asan_ledger;
  am_sep      : ivs_sep (vm_maps (m_vmmaps mo));
  am_bounds   : Forall (fun iv => 0 < bv_unsigned (snd iv) /\ bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0
                                  /\ 0 < bv_unsigned (fst iv)
                                  /\ (bv_unsigned (fst iv) + bv_unsigned (snd iv) <= AIMG_LO \/ AIMG_HI <= bv_unsigned (fst iv))
                                  /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= bv_unsigned sp - 8388608)
                       (vm_maps (m_vmmaps mo));
  am_lazy_bounds : Forall (fun iv => (bv_unsigned (fst iv) + bv_unsigned (snd iv) <= AIMG_LO \/ AIMG_HI <= bv_unsigned (fst iv))
                                     /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= bv_unsigned sp - 8388608)
                          (m_vm_lazy mo);
  am_noaccess_wf : Forall (fun iv => bv_unsigned (fst iv) + bv_unsigned (snd iv) <= 2 ^ 64) (vm_noaccess (m_vmmaps mo));
  am_noaccess_sub : forall z, MainExport.in_ivs z (vm_noaccess (m_vmmaps mo)) -> MainExport.in_ivs z (vm_maps (m_vmmaps mo));
  am_totsz    : ivs_sum (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) <= asan_totsz + RESX_BYTES;   (*           : + the pair *)
  (* [comment removed for export] *)
  am_nonlazy  : nonlazy_bytes mo <= asan_eager;
  am_abytes   : ivz_bytes (allow_of ASHOFF V asan_vis) <= asan_abytes;
  am_budget   : nonlazy_bytes mo + ivz_bytes (allow_of ASHOFF V asan_vis) <= AsanInit.LIMIT;   (* [comment removed for export] *)
  am_allow_wf : ivz_wf (allow_of ASHOFF V asan_vis);
  am_mat_nodup : List.NoDup (m_vm_materialized mo);
  am_mat      : forall p, In p (m_vm_materialized mo) ->
                  bv_unsigned p mod 4096 = 0 /\ page_in_ranges p (m_vm_lazy mo) = true /\ aallowed (allow_of ASHOFF V asan_vis) p;
  (* the start's noaccess and lazy layout (          's K2 / K13 / K14 / K16): noaccess entries are non-empty, lazy
     addresses are mapped, lazy ranges are page aligned, and each KNONEW map is noaccess exactly outside its window *)
  am_napos    : Forall (fun iv => 0 < bv_unsigned (snd iv)) (vm_noaccess (m_vmmaps mo));
  am_lzsub    : forall z, MainExport.in_ivs z (m_vm_lazy mo) -> MainExport.in_ivs z (vm_maps (m_vmmaps mo));
  am_lzal     : Forall (fun iv => bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0) (m_vm_lazy mo);
  am_win      : Forall (win_entry_den V mo) asan_windows;
  (*                        cs_ok's co_mres / co_vdso at main's entry (                         aml_mres / aml_vdso) *)
  am_mres     : Forall (fun iv => Forall (iv_disjoint iv) (vm_reserved (m_vmmaps mo))) (vm_maps (m_vmmaps mo));
  am_vdso     : incl (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo))) (vm_reserved (m_vmmaps mo));
  (*            (item 3 step 2): the working folder at main's entry, from cs_ok's co_cwd *)
  am_cwd      : m_cwd mo = cwd;
  (*            (item 3 step 2): the channel reader at main's entry, from cs_ok's co_chan *)
  am_chan     : m_channel_reader mo = chan;
  (*                       (                /    ): the mmap base at main's entry is at least MBASE_MIN
     (= State.mmap_base_min), from cs_ok's co_mbase (the launch's Run.valid_mmap_base; no start-up step changes it) *)
  am_mbase    : MBASE_MIN <= bv_unsigned (vm_mmap_base (m_vmmaps mo))
}.
(*            (item 3 step 2): the record parameter cwd is implicit in the projections, so every
   `am_X _ _ _ _ H` use outside keeps its arity (cwd is read off H) *)
Arguments am_halted V sp fs {cwd chan} mo _.
Arguments am_fds V sp fs {cwd chan} mo _.
Arguments am_fs V sp fs {cwd chan} mo _.
Arguments am_reserved V sp fs {cwd chan} mo _.
Arguments am_limit V sp fs {cwd chan} mo _.
Arguments am_brk V sp fs {cwd chan} mo _.
Arguments am_start_brk V sp fs {cwd chan} mo _.
Arguments am_top V sp fs {cwd chan} mo _.
Arguments am_usp V sp fs {cwd chan} mo _.
Arguments am_maps V sp fs {cwd chan} mo _.
Arguments am_kinds V sp fs {cwd chan} mo _.
Arguments am_sep V sp fs {cwd chan} mo _.
Arguments am_bounds V sp fs {cwd chan} mo _.
Arguments am_lazy_bounds V sp fs {cwd chan} mo _.
Arguments am_noaccess_wf V sp fs {cwd chan} mo _.
Arguments am_noaccess_sub V sp fs {cwd chan} mo _.
Arguments am_totsz V sp fs {cwd chan} mo _.
Arguments am_nonlazy V sp fs {cwd chan} mo _.
Arguments am_abytes V sp fs {cwd chan} mo _.
Arguments am_budget V sp fs {cwd chan} mo _.
Arguments am_allow_wf V sp fs {cwd chan} mo _.
Arguments am_mat_nodup V sp fs {cwd chan} mo _.
Arguments am_mat V sp fs {cwd chan} mo _.
Arguments am_napos V sp fs {cwd chan} mo _.
Arguments am_lzsub V sp fs {cwd chan} mo _.
Arguments am_lzal V sp fs {cwd chan} mo _.
Arguments am_win V sp fs {cwd chan} mo _.
Arguments am_mres V sp fs {cwd chan} mo _.
Arguments am_vdso V sp fs {cwd chan} mo _.
Arguments am_cwd V sp fs {cwd chan} mo _.
Arguments am_chan V sp fs {cwd chan} mo _.
Arguments am_mbase V sp fs {cwd chan} mo _.

(* [comment removed for export] *)
(*                       (lps          launch block;                                   items 2-3): the plan's V 4 is
   now the odd-item gap (in words) plus 4 per CONFIG_RSEQ pair (=                          a_W; AT_RANDOM =
   auxv + 432 + 8 * V 4), no longer the string-area word count; [en] is kept for the old signature. *)
Definition Wblk (en : ExecEntry) (inp : ProcInput) : Z :=
  (Z.of_nat (length (in_argv inp)) + Z.of_nat (length (in_envp inp)) + 3) mod 2
  + (if kb_rseq (in_kernel inp) then 4 else 0).

(*                        the bytes the start-up never writes, on the new block (=                          a_hidden):
   the envp array with its NULL, AT_RANDOM's 16 bytes (the start-up only reads them, __init_ssp), and the strings at
   the stack top up to the stack VMA's end *)
Definition hidden_arg (en : ExecEntry) (inp : ProcInput) (a : Z) : Prop :=
  let usp := bv_unsigned (en_sp en) in
  let argc := Z.of_nat (length (in_argv inp)) in
  let envc := Z.of_nat (length (in_envp inp)) in
  let rz := kb_rseq (in_kernel inp) in
  (usp + 8 * argc + 16 <= a < usp + 8 * argc + 8 * envc + 24)
  \/ (InitMem.rnd_addr rz (en_sp en) (in_argv inp) (in_envp inp) <= a
      < InitMem.rnd_addr rz (en_sp en) (in_argv inp) (in_envp inp) + 16)
  \/ (InitMem.str_base (ed_top (en_draw en)) (in_argv inp) (in_envp inp) (in_execfn inp) <= a
      < bv_unsigned (ed_top (en_draw en))).

(*                        the launch block as the loader wrote it (=                          a_launch_mem) *)
Definition launch_mem (en : ExecEntry) (inp : ProcInput) : word -> option byte :=
  wrap_mem inp (en_mmap_base en) a_phdrs (Z_to_bv 64 (Z.of_N a_init_pc)) (en_sp en) (en_draw en).

(*                        the argv[0] and argv[1] (or NULL) pointer cells at usp + 8 / usp + 16 hold the loader's
   pointers (Lib/InitMem.argv_ptrs). 11-15 carried them as MRo memory facts with V-expression values; on the new block
   the values are the string base below the stack top, which the start-up's knowledge holds as the K_STR blob
   (AsanInit.argv0_word_ok / argv1_word_ok), so the facts export has no MRo for them. *)
Definition argv_cells (en : ExecEntry) (inp : ProcInput) (m : word -> option byte) : Prop :=
  let AP := InitMem.argv_ptrs (ed_top (en_draw en)) (in_argv inp) (in_envp inp) (in_execfn inp) ++ [Z_to_bv 64 0] in
  bytes_at asegs m (bv_unsigned (en_sp en) + 8) (word_to_le_bytes 8 (nth 0 AP (Z_to_bv 64 0)))
  /\ bytes_at asegs m (bv_unsigned (en_sp en) + 16) (word_to_le_bytes 8 (nth 1 AP (Z_to_bv 64 0))).

(*                       (G1a): the auxv cells at usp + 8 argc + 8 envc + 24 hold the launch's auxv words
   (Lib/InitMem.auxv_words = StackLayout.auxv_entries of Run.launch_auxv: 27 entries, 29 with CONFIG_RSEQ). Eleven of
   the value words are blobs of the start-up's knowledge (AsanPlanCore.auxv_kn: K_AX i, K_GID), so the facts export
   has no MRo for them; this conjunct carries them (the form of argv_cells). *)
Definition auxv_cells (en : ExecEntry) (inp : ProcInput) (m : word -> option byte) : Prop :=
  bytes_at asegs m
    (bv_unsigned (en_sp en) + 8 * Z.of_nat (length (in_argv inp)) + 8 * Z.of_nat (length (in_envp inp)) + 24)
    (Arr.u64s (InitMem.auxv_words (launch_auxv inp (en_sp en) (en_mmap_base en)) a_phdrs (Z_to_bv 64 (Z.of_N a_init_pc))
                 (en_sp en) (ed_top (en_draw en)) (in_argv inp) (in_envp inp) (in_execfn inp)
                 (in_uid inp) (in_gid inp) (in_hwcap inp))).

(* [comment removed for export] *)
Definition ashadow (a : Z) : Prop := (0x7fff7000 <= a < 0x8fff7000) \/ (0x2008fff7000 <= a < 0x10007fff8000).
Definition ASHADOWS : list (Z * Z) := [(0x7fff7000, 0x8fff7000); (0x2008fff7000, 0x10007fff8000)].
Definition ashadow_vis (V : nat -> Z) (a : Z) : Prop :=
  exists bn, In bn asan_vis_app /\ ASHOFF + zv V (fst bn) / 8 <= a < ASHOFF + (zv V (fst bn) + zv V (snd bn)) / 8.
(* [comment removed for export] *)
Definition ashadow0 (V : nat -> Z) (m : word -> option byte) : Prop :=
  forall a, ashadow a -> ~ ashadow_vis V a -> m (wa a) = Some (Z_to_bv 8 0).

(* [comment removed for export] *)
Definition asan_mem_facts_w (w : bool) : list mfact := if w then asan_mem_facts_w1 else asan_mem_facts_w2.
Definition asan_pure_facts_w (w : bool) : list pfact := if w then asan_pure_facts_w1 else asan_pure_facts_w2.

(*            #           (                , the ROBUST form): the plan variable that register x<i> holds at
   main's entry, read off the stage-2 hole state HS_asan2_1 (hs2_regs: every asan_hs2 r h has its registers),
   so a new start-up dump changes nothing here; amain_bridge_w's register proof unfolds it by cbn *)
Definition rvar (i : nat) : nat :=
  match nth i (s_regs (a_ss HS_asan2_1)) (ELit 0) with EVar k => k | _ => 0%nat end.

Definition amain_at (en : ExecEntry) (inp : ProcInput) (ms : machine_state) (mo : Model) : Prop :=
  let usp := bv_unsigned (en_sp en) in
  let argc := Z.of_nat (length (in_argv inp)) in
  let envc := Z.of_nat (length (in_envp inp)) in
  exists (w : bool) (V : nat -> Z) (m : word -> option byte),
    ms = MS (mkR (Z_to_bv 64 ARA) (Z_to_bv 64 (usp - 48)) (Z_to_bv 64 AGP) (Z_to_bv 64 ATP)
                 (Z_to_bv 64 (V (rvar 5))) (Z_to_bv 64 (V (rvar 6))) (Z_to_bv 64 (V (rvar 7)))
                 (Z_to_bv 64 (usp + 8)) (Z_to_bv 64 argc) (Z_to_bv 64 argc) (Z_to_bv 64 (usp + 8))
                 (Z_to_bv 64 (usp + 8 * argc + 16)) (Z_to_bv 64 0x6000000000000000)
                 (Z_to_bv 64 (V (rvar 14))) (Z_to_bv 64 (V (rvar 15))) (Z_to_bv 64 (V (rvar 16))) (Z_to_bv 64 (V (rvar 17)))
                 (Z_to_bv 64 AMAIN) (Z_to_bv 64 (usp + 8 * argc + 16))
                 (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
                 (Z_to_bv 64 (V (rvar 28))) (Z_to_bv 64 (V (rvar 29))) (Z_to_bv 64 (V (rvar 30))) (Z_to_bv 64 (V (rvar 31))))
            bvmap_empty (Z_to_bv 64 AMAIN) (Z_to_bv 32 0) None m (seg_rom asegs)
    /\ (forall n, 0 <= V n < 2 ^ 64)
    (* [comment removed for export] *)
    /\ (V 0%nat = usp / 32768 /\ V 6%nat = usp mod 4096 / 16 /\ V 10%nat = usp mod 32768 / 4096
        /\ 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat = usp
        /\ V 1%nat = argc /\ V 2%nat = envc
        /\ V 3%nat = Z.of_nat (length (nth 0 (in_argv inp) [])) /\ V 7%nat = Z.of_nat (length (nth 1 (in_argv inp) []))
        /\ V 4%nat = Wblk en inp /\ V 5%nat = bv_unsigned (en_brk en) / 4096 /\ V 8%nat = bv_unsigned (in_uid inp)
        /\ V 9%nat = bv_unsigned (in_hwcap inp))
    /\ Forall (mfact_ok asegs V m) (asan_mem_facts ++ asan_mem_facts_w w)
    /\ Forall (pfact_ok V) (asan_pure_facts ++ asan_pure_facts_w w)
    /\ mem_inv asegs m
    /\ stk asegs m (usp - A_STKW) usp   (*           : was 8 MiB (                       item 1) *)
    /\ (forall a, hidden_arg en inp a -> m (wa a) = launch_mem en inp (wa a))
    /\ ashadow0 V m
    /\ amodel V (en_sp en) (in_fs inp) (in_cwd inp) (in_channel_reader inp) mo
    /\ argv_cells en inp m   (*           : NEW *)
    /\ auxv_cells en inp m.  (*           : NEW (G1a) *)

(* [comment removed for export] *)
Lemma ashadow0_range : forall V m lo n,
  ashadow0 V m -> 0 < n ->
  (forall a, lo <= a < lo + n -> ashadow a /\ ~ ashadow_vis V a) ->
  (forall i, 0 <= i < n -> m (wa (lo + i)) = Some (Z_to_bv 8 0))
  /\ wr_at asegs m lo n /\ rw_cells asegs m lo [CB (Z.to_nat n) (zeros n)].
Proof.
  intros V m lo n H0 Hn HR.
  assert (Z0 : forall i, 0 <= i < n -> m (wa (lo + i)) = Some (Z_to_bv 8 0)).
  { intros i Hi. destruct (HR (lo + i) ltac:(lia)) as (S1 & S2). exact (H0 _ S1 S2). }
  split; [exact Z0|].
  destruct (HR lo ltac:(lia)) as (Slo & _). destruct (HR (lo + n - 1) ltac:(lia)) as (Shi & _). unfold ashadow in Slo, Shi.
  apply overlay_zero_rw; [lia| unfold MainExport.two64; lia| lia| exact Z0].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition sub_of (bn : zexp * zexp) (b' : zexp) (n' : Z) : bool :=
  match snd bn with
  | ZLit nn =>
      (zexp_eqb (fst bn) b' && (0 <=? nn) && (nn <=? n'))
      || match fst bn with
         | ZAdd b0 (ZLit k) => zexp_eqb b0 b' && (0 <=? k) && (0 <=? nn) && (k + nn <=? n')
         | _ => false
         end
  | _ => false
  end.

Lemma sub_of_sound : forall V bn b' n', sub_of bn b' n' = true ->
  zv V b' <= zv V (fst bn) /\ zv V (fst bn) + zv V (snd bn) <= zv V b' + n'.
Proof.
  intros V [b n] b' n' H. unfold sub_of in H. cbn [fst snd] in *. destruct n as [nn| | | | |]; try discriminate.
  apply orb_prop in H as [H|H].
  - apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2]. apply zexp_eqb_eq in H1. subst b'.
    apply Z.leb_le in H2. apply Z.leb_le in H3. cbn [zv]. lia.
  - destruct b as [| |b0 k| | |]; try discriminate. destruct k as [k| | | | |]; try discriminate.
    apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    apply zexp_eqb_eq in H1. subst b'. apply Z.leb_le in H2. apply Z.leb_le in H3. apply Z.leb_le in H4. cbn [zv]. lia.
Qed.

(* [comment removed for export] *)
Definition band_fact (blo blen : Z) (PF : list pfact) (bn : zexp * zexp) : bool :=
  existsb (fun f => match f with
                    | PDisj b' n' (ZLit c) d => (c =? blo) && (d =? blen) && sub_of bn b' n'
                    | _ => false
                    end) PF.

Lemma band_fact_sound : forall V blo blen PF bn a, Forall (pfact_ok V) PF -> band_fact blo blen PF bn = true ->
  blo <= a < blo + blen -> ~ (zv V (fst bn) <= a < zv V (fst bn) + zv V (snd bn)).
Proof.
  intros V blo blen PF bn a HPF H Ha Hin. unfold band_fact in H. apply existsb_exists in H as (f & Hf & Hm).
  destruct f as [| |b' n' c d|]; try discriminate. destruct c as [c| | | | |]; try discriminate.
  apply andb_prop in Hm as [Hm H3]. apply andb_prop in Hm as [H1 H2]. apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. subst c d.
  pose proof (sub_of_sound V bn b' n' H3) as [S1 S2].
  pose proof (proj1 (Forall_forall _ _) HPF _ Hf) as D. cbn [pfact_ok zv] in D. lia.
Qed.

(* [comment removed for export] *)
Definition shad_clear (VR : vranges) (PF : list pfact) (bn : zexp * zexp) : bool :=
  range_clear ASHADOWS VR bn || band_fact ABAND_LO ABAND_LEN PF bn.

Lemma shad_clear_sound : forall V VR PF bn a, vr_sound V VR -> Forall (pfact_ok V) PF -> shad_clear VR PF bn = true ->
  (exists s, In s ASHADOWS /\ fst s <= a < snd s) -> ~ (zv V (fst bn) <= a < zv V (fst bn) + zv V (snd bn)).
Proof.
  intros V VR PF bn a HV HPF H HS. unfold shad_clear in H. apply orb_prop in H as [H|H].
  - exact (range_clear_sound V VR ASHADOWS bn a HV H HS).
  - apply (band_fact_sound V ABAND_LO ABAND_LEN PF bn a HPF H).
    destruct HS as (s & Hs & Ha). unfold ABAND_LO, ABAND_LEN. cbn in Hs. destruct Hs as [<-|[<-|[]]]; cbn in Ha; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(*                        the four stage-2 hole states (       's asan_hs2 r h, h = 1 or 2) are the hole states of
   AHC.HS2 r, and each agrees with 11-15's HS_asan2_1 on the registers, pc, fd table, break and AT_RANDOM's blob entry *)
Lemma hs_get_in : forall m h ch, AHS.hs_get m h = Some ch -> In h (map fst m) /\ ch = AHS.get0 m h.
Proof.
  intros m h ch H. split.
  - induction m as [|[h' c] rm IH]; cbn in H |- *; [discriminate|].
    destruct (Nat.eqb h h') eqn:E; [left; apply Nat.eqb_eq in E; congruence | right; exact (IH H)].
  - unfold AHS.get0. rewrite H. reflexivity.
Qed.
Lemma keys2 : forall b : bool, map fst (if b then HS2_t else HS2_f) = [1%nat; 2%nat].
Proof. intros [|]; vm_compute; reflexivity. Qed.
Lemma hs2_some : forall r h ch, AHC.HS2 r h = Some ch -> (h = 1 \/ h = 2)%nat /\ ch = asan_hs2 r h.
Proof.
  intros r h ch H. unfold AHC.HS2 in H. destruct (hs_get_in _ _ _ H) as [Hin ->]. rewrite keys2 in Hin.
  split; [cbn in Hin; destruct Hin as [<-|[<-|[]]]; [left|right]; reflexivity | reflexivity].
Qed.
Lemma hs2_regs : forall r h, (h = 1 \/ h = 2)%nat -> s_regs (a_ss (asan_hs2 r h)) = s_regs (a_ss HS_asan2_1).
Proof. ltac2:(KReplay.run1z (kr_t_MainEntry ()) [] "#%L3p%1p'2g0000S10Q10g000PS11g000oS12g001IS13Q11f0g001cS14g002BS15O1O3Q!sB&Q14!s%$5O1O1S16O3O2S17Q13g002aS18g003AS19O1g004MS1:g005YS1;g006eS1<f2f1O2O1O1Q1:Q!s>$87!sv%=O3pB1000i201hpB1120f0Q11Q17Q12!tT&1!tQ+3S1>!s;,6O3S1?!s6$8Q19!t-'Q1<g009LS1@f2!tG'=O3f0!sa&2!sv/Ag009lS1B!tD$!s>%!s1$!s|5Q1@f0!sw-pB0120S1Cg00:J!sU'g00:dS1DQ19g00;DS1Eg00<PS1FO1Q!s>$Q!s9%nS1Gg00=LS1HQ1Hg00>1S1IQ1IQ1HQ!s/&!s2+H!s>4!sD&g00>VS1JO1!s$KQ!tl'?;S1Kg00@GS1LQ1KQ1Lg00A3S1Mg00B?S1NQ1EQ1G!tG$!s%M!tZ&S1OO1S1P!tN3S1Q!s3,g00BkS1R!wX+S!tW%Q1MQ!tM,!sj$S1TQ1R!zR'!s%%6!s{,U!zx%!s]/!t6$!sZ4U!sZ,VO1O3O3S1WO3S1X!w`%D7!uE1IQ!v|/S1Y!s/$3!x;+!v?II!u<$S1ZO1!s$;!sx=!xo/H!s24!y++Y!t&=!s$/!t6'!v62!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%qV!$>9D!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$=S1[!%/b2[O1S1\!s<3\O1S1]!s<,!%4>$X!%1O&O!ss%^O3S1_!s`1!%;o%`!s<'!s/+_!sr1!s+%!%5A1^Q1`O3Q1WO3O3Q1TO3S1a!%3lQ!s%~!s%R!%4:I!s$s!wV1]O1S1b!s<3bO1S1c!s<3cO1S1d!s<3dO1S1e!%7B8!%=9-!%7K4!sA%Z!u#K!xX/!%>i-!s4~!s4%!u^%eO1S1f!s<3fO1S1g!s<3gO1S1h!s<3hO!%=e$DUQ19!%<F$!s$`2S1i!%Bf9!|z+!%Bl+df3f0O6i211HpB0121f0O1!%Cy+6O3S1jQ!%Co%6Q1CQ!t,>6!t$5!s{,n20010!s#$211000!s'$!sF%!%DC$!%FA,>Q!%Ez;E5S1k!%Ez3AQ!%EcHk!%Ec7l!uL<k!vS=!vN/!vA/!ss@!vAbi221bn0112200020101i231r!sD$3o").
Qed.
Lemma hs2_pc : forall r h, (h = 1 \/ h = 2)%nat -> pc (asan_hs2 r h) = AMAIN.
Proof. intros [|] h [-> | ->]; vm_compute; reflexivity. Qed.
Lemma hs2_fd : forall r h, (h = 1 \/ h = 2)%nat -> a_fd (asan_hs2 r h) = FdStd.
Proof. intros [|] h [-> | ->]; vm_compute; reflexivity. Qed.
Lemma hs2_brk : forall r h, (h = 1 \/ h = 2)%nat -> a_brk (asan_hs2 r h) = EVar V_VMBRK.
Proof. intros [|] h [-> | ->]; vm_compute; reflexivity. Qed.
Lemma hs2_atr : forall r h, (h = 1 \/ h = 2)%nat -> existsb (kentry_eqb atr_entry) (kn (asan_hs2 r h)) = true.
Proof. intros [|] h [-> | ->]; vm_compute; reflexivity. Qed.
Lemma hs2_argv0 : forall r h, (h = 1 \/ h = 2)%nat ->
  existsb (kentry_eqb (KWord (SA e_sp0 8) 8 e_str0)) (kn (asan_hs2 r h)) = true.
Proof. intros [|] h [-> | ->]; vm_compute; reflexivity. Qed.
Lemma hs2_argv1 : forall r h, (h = 1 \/ h = 2)%nat -> existsb (kentry_eqb (kw_argv1 e_argv1w)) (kn (asan_hs2 r h)) = true.
Proof. intros [|] h [-> | ->]; vm_compute; reflexivity. Qed.
(*                       (G1a): every auxv entry of the start-up's knowledge (AsanPlanCore.auxv_kn) is still known at
   the handoff, in all four stage-2 hole states *)
Lemma hs2_auxv : forall r h, (h = 1 \/ h = 2)%nat ->
  forallb (fun K => existsb (kentry_eqb K) (kn (asan_hs2 r h))) (auxv_kn r ASAN) = true.
Proof. intros [|] h [-> | ->]; vm_compute; reflexivity. Qed.

(*            (G1a): the shape of auxv_kn: entry j is the 8-byte word j of the vector (a KWord or a KBlob at
   e_auxb + 8 j), and its expressions name only the launch variables below NX0 *)
Definition aux_slot_ok (j : nat) (K : kentry) : bool :=
  match K with
  | KWord (SA b o) w v =>
      expr_eqb b (fst e_auxb) && Z.eqb o (snd e_auxb + 8 * Z.of_nat j) && Nat.eqb w 8
      && AxSymRun3.expr_vars_lt NX0 b && AxSymRun3.expr_vars_lt NX0 v
  | KBlob (SA b o) (ELit n) _ =>
      expr_eqb b (fst e_auxb) && Z.eqb o (snd e_auxb + 8 * Z.of_nat j) && Z.eqb n 8
      && AxSymRun3.expr_vars_lt NX0 b
  | _ => false
  end.
Definition aux_slots_ok (l : list kentry) : bool :=
  forallb (fun p => aux_slot_ok (fst p) (snd p)) (combine (seq 0 (length l)) l).
Lemma aux_slots : forall r, aux_slots_ok (auxv_kn r ASAN) = true /\ length (auxv_kn r ASAN) = (2 * auxv_count r)%nat.
Proof. intros []; split; vm_compute; reflexivity. Qed.
Lemma aux_slot_nth : forall l j d, aux_slots_ok l = true -> (j < length l)%nat -> aux_slot_ok j (nth j l d) = true.
Proof.
  intros l j d H Hj. unfold aux_slots_ok in H. rewrite forallb_forall in H.
  apply (H (j, nth j l d)).
  assert (E : (j, nth j l d) = nth j (combine (seq 0 (length l)) l) (0%nat, d)).
  { rewrite combine_nth by (rewrite length_seq; reflexivity). rewrite seq_nth by exact Hj. reflexivity. }
  rewrite E. apply nth_In. rewrite length_combine, length_seq, Nat.min_id. exact Hj.
Qed.
Lemma auxb_off : snd e_auxb = 24.
Proof. vm_compute. reflexivity. Qed.
(* a read of a restricted memory, at an address no segment covers, is a read of the full memory *)
Lemma mrd_restrict_some : forall (segs : list Segment) (h : word -> bool) (M : word -> option byte) y b,
  mrd segs (mrestrict h M) y = Some b -> seg_rom segs y = None -> mrd segs M y = Some b.
Proof.
  intros segs h M y b H HR. unfold mrd, mrestrict in *. destruct (h y); [|exact H].
  change (seg_rom segs y = Some b) in H. rewrite HR in H. discriminate H.
Qed.
Lemma mrd_restrict_some' : forall (segs : list Segment) (h : word -> bool) (M : word -> option byte) y b,
  mrestrict h M y = Some b -> mrd segs M y = Some b.
Proof. intros segs h M y b H. unfold mrd, mrestrict in *. destruct (h y); [discriminate H|]. rewrite H. reflexivity. Qed.
Lemma adenot_wa : forall E a n, flat E a n -> adenot E a = wa (estart E a).
Proof.
  intros E a n Hf. apply bv_eq. rewrite (flat_u E a n Hf). destruct Hf as (F1 & F2 & _).
  rewrite wa_unsigned by lia. reflexivity.
Qed.

(*           : the pieces of valid_input_either the start-up uses *)
Lemma vie_parts : forall inp, valid_input_either inp ->
  valid_argv (in_argv inp) /\ valid_envp (in_envp inp) /\ valid_launch inp /\ valid_id (in_uid inp)
  /\ valid_hwcap (in_hwcap inp).
Proof.
  intros inp (Hva & Hve & _ & Hcr & _ & _ & Hhw & _ & _ & VL & _).
  destruct Hcr as [Huid _]. exact (conj Hva (conj Hve (conj VL (conj Huid Hhw)))).
Qed.

(*           : the image's entry word *)
Lemma entry_pc : Z.of_N a_init_pc = a_entry ASAN.
Proof. vm_compute. reflexivity. Qed.

(*                        replacing the ROM on both sides keeps a configuration equivalence (       's msrom) *)
Lemma cfg_eqv_msrom : forall r ms1 ms2 mo, cfg_eqv (mkCfg ms1 mo) (mkCfg ms2 mo) ->
  cfg_eqv (mkCfg (msrom r ms1) mo) (mkCfg (msrom r ms2) mo).
Proof.
  intros r ms1 ms2 mo [(H1 & H2 & H3 & H4 & H5 & H6 & H7 & _) H9]. split; [|exact H9].
  cbn [cfg_ms]. unfold ms_eqv, msrom. cbn [ms_regs ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_mem ms_rom].
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 eq_refl))))))).
Qed.

Section Bridge.
  (*                        AsanBoot's launch variables and hypotheses (lps         ) *)
  Variables (sp brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
  Hypothesis Hsp : valid_sp sp.
  Hypothesis Hbrk : valid_brk ASEGS brk0.
  Hypothesis Hmb : valid_mmap_base mbase.
  Hypothesis Hva : valid_argv (in_argv inp).
  Hypothesis Hve : valid_envp (in_envp inp).
  Hypothesis VLAUNCH : valid_launch inp.
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp.
  Hypothesis Huid : valid_id (in_uid inp).
  Hypothesis Hhw : valid_hwcap (in_hwcap inp).
  Local Notation r := (kb_rseq (in_kernel inp)).
  Local Notation fs := (in_fs inp).
  #[local] Notation fsys := (APS.mkLaunchFs (mkFsState (in_fs inp) (in_cwd inp)) (in_channel_reader inp)).   (*            (item 3 step 2): cs_ok's FS0 *)

  Definition en0 : ExecEntry := mkEntry sp brk0 mbase draw.

  #[local] Abbreviation SINV := (SINV0 ASAN APH sp brk0 mbase inp draw).
  #[local] Abbreviation argH := (argH0 sp inp draw).
  #[local] Abbreviation E0a := (AsanInit.E0 ASAN APH sp brk0 mbase inp draw).
  #[local] Abbreviation LIM := AsanInit.LIMIT.

  Let AH := argH0_high sp brk0 mbase inp draw Hsp Hva Hve LOK.

  (* the launch memory of en0 is the start-up's FULL0 *)
  Lemma launch_mem_FULL0 : forall a, launch_mem en0 inp a = AsanInit.FULL0 ASAN APH sp mbase inp draw a.
  Proof. intros a. unfold launch_mem, AsanInit.FULL0, AsanInit.entry0, en0. cbn [en_sp en_mmap_base en_draw]. rewrite entry_pc. reflexivity. Qed.

  (*           : the argv[1] slot (argv[1] for argc >= 2, else the NULL) is the start-up's e_argv1w at the start
     (the computation of AsanInit.argv1_word_ok) *)
  Lemma ap_nth1 : nth 1 (InitMem.argv_ptrs (ed_top draw) (in_argv inp) (in_envp inp) (in_execfn inp) ++ [Z_to_bv 64 0])
                    (Z_to_bv 64 0) = edenot E0a e_argv1w.
  Proof.
    pose proof (AsanInit.len_av sp inp draw Hva) as LA.
    pose proof (AsanInit.SB_bnd sp brk0 mbase inp draw Hsp Hva Hve LOK) as SBB.
    pose proof (AsanInit.u_e_str1 ASAN APH sp brk0 mbase inp draw Hsp Hva Hve LOK) as U.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanPlanSound.APS.uE in U.
    assert (Hw1 : edenot E0a e_argv1w
                  = if (1 <? Z.of_nat (length (in_argv inp))) then edenot E0a e_str1 else Z_to_bv 64 0).
    { unfold e_argv1w. cbn [edenot].
      destruct (AsanInit.uE0 ASAN APH sp brk0 mbase inp draw Hsp Hva Hve LOK) as (_ & _ & U3 & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanPlanSound.APS.uE in U3. cbn [edenot] in U3.
      apply bv_eq. rewrite u_mul64, u_sltu64, AgentLib.u64_lit, U3 by lia.
      pose proof (u64_range (edenot E0a e_str1)).
      destruct (1 <? Z.of_nat (length (in_argv inp)));
        [rewrite Z.mul_1_l, Z.mod_small by lia; reflexivity | rewrite AgentLib.u64_lit by lia; reflexivity]. }
    rewrite Hw1. clear Hw1. unfold InitMem.argv_ptrs.
    destruct (1 <? Z.of_nat (length (in_argv inp))) eqn:Hc.
    - apply Z.ltb_lt in Hc.
      rewrite (AsanInit.str_ptrs_2nd sp sp inp draw (InitMem.str_base (ed_top draw) (in_argv inp) (in_envp inp) (in_execfn inp))
                 (in_argv inp) ltac:(lia)).
      apply bv_eq. rewrite U. apply AgentLib.u64_lit. lia.
    - apply Z.ltb_ge in Hc.
      rewrite (AsanInit.str_ptrs_one sp sp inp draw (InitMem.str_base (ed_top draw) (in_argv inp) (in_envp inp) (in_execfn inp))
                 (in_argv inp) ltac:(lia)). reflexivity.
  Qed.

  (*                       (G1a): the auxv cells at the handoff, from the knowledge's auxv entries. Entry j of
     auxv_kn is word j of the vector (aux_slots). The handoff (env agreement of SINV) and the launch
     (AsanInit.init_kn_ok) read the same bytes there, and the launch block holds the auxv words (AsanInit.aux_bytes). *)
  Lemma auxv_cells_kn : forall E hs R FULL mo,
    cs_ok ASEGS ASAN LIM SINV argH fsys E hs R FULL mo ->
    forallb (fun K => existsb (kentry_eqb K) (kn hs)) (auxv_kn r ASAN) = true ->
    auxv_cells en0 inp FULL.
  Proof.
    intros E hs R FULL mo HC HKX.
    pose proof (co_sinv _ _ _ _ _ _ _ _ _ _ _ HC) as [Hev [_ Heb]].
    assert (HAG : env_agree NX0 E E0a) by (split; [exact Hev | exact Heb]).
    pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ HC) as KOK.
    pose proof (AsanInit.init_kn_ok ASEGS ASAN APH sp brk0 mbase inp draw asan_img_facts Hsp Hbrk Hva Hve VLAUNCH LOK
                  Huid Hhw LIM) as KOK0.
    pose proof (AsanInit.aux_bytes ASEGS ASAN APH sp brk0 mbase inp draw Hsp LOK) as AB.
    pose proof (AsanInit.usp_lo sp Hsp) as LO.
    pose proof (AsanInit.AE0_length ASAN APH sp mbase inp draw) as AEL.
    pose proof (AsanInit.AW_len ASAN APH sp mbase inp draw) as AWL.
    pose proof (AsanInit.auxb_u ASAN APH sp brk0 mbase inp draw Hsp Hva Hve LOK) as AU0.
    destruct (aux_slots r) as [SL KL].
    unfold auxv_cells. cbn [en0 en_sp en_mmap_base en_draw].
    rewrite entry_pc. change a_phdrs with APH.
    unfold AsanInit.entry0 in AB, AWL.
    set (AW := InitMem.auxv_words (launch_auxv inp sp mbase) APH (Z_to_bv 64 (a_entry ASAN)) sp (ed_top draw)
                 (in_argv inp) (in_envp inp) (in_execfn inp) (in_uid inp) (in_gid inp) (in_hwcap inp)) in *.
    set (AUX := bv_unsigned sp + 8 * Z.of_nat (length (in_argv inp)) + 8 * Z.of_nat (length (in_envp inp)) + 24) in *.
    destruct AB as (B1 & B2 & B3).
    split; [exact B1|]. split; [exact B2|].
    intros i Hi. rewrite <- (B3 i Hi).
    rewrite Arr.u64s_length in Hi, B2.
    pose proof (Nat.div_mod i 8 ltac:(lia)) as DM. pose proof (Nat.mod_upper_bound i 8 ltac:(lia)) as MU.
    set (j := (i / 8)%nat) in *. set (k := (i mod 8)%nat) in *. clearbody j k.
    assert (Hj : (j < length (auxv_kn r ASAN))%nat) by lia.
    replace (AUX + Z.of_nat i) with (AUX + 8 * Z.of_nat j + Z.of_nat k) by lia.
    assert (SRy : seg_rom asegs (wa (AUX + 8 * Z.of_nat j + Z.of_nat k)) = None).
    { apply (APS.seg_rom_off_hull ASEGS ASAN asan_in_hull). unfold APS.in_hull. cbn [img_lo img_hi ASAN].
      apply andb_false_iff. right. apply Z.ltb_ge. rewrite wa_unsigned by lia. unfold AUX in *. lia. }
    set (K := nth j (auxv_kn r ASAN) (KImg 0 0)).
    pose proof (aux_slot_nth _ j (KImg 0 0) SL Hj) as SK. fold K in SK.
    assert (HinK : In K (auxv_kn r ASAN)) by (apply nth_In; exact Hj).
    assert (HinF : In K (kn hs)).
    { rewrite forallb_forall in HKX. specialize (HKX K HinK). apply existsb_exists in HKX as [K' [HK' EK]].
      apply kentry_eqb_eq in EK. subst K'. exact HK'. }
    assert (HinI : In K (init_kn r ASAN)).
    { unfold init_kn, init_kn_with. apply in_or_app. right. apply in_or_app. left. exact HinK. }
    pose proof (proj1 (Forall_forall _ _) KOK _ HinF) as KF.
    pose proof (proj1 (Forall_forall _ _) KOK0 _ HinI) as KI.
    clearbody K. clear HinK HinF HinI.
    destruct K as [a w v|a n|a n kk|lo hi|x m|x lo hi|a n|a1 n1 a2 n2|a n c|a n];
      try (cbn [aux_slot_ok] in SK; discriminate SK).
    - (* a KWord: both reads are rdn of 8 bytes at the same address *)
      destruct a as [b o]. cbn [aux_slot_ok] in SK. rewrite !andb_true_iff in SK.
      destruct SK as ((((S1 & S2) & S3) & S4) & S5).
      apply expr_eqb_eq in S1. apply Z.eqb_eq in S2. apply Nat.eqb_eq in S3. subst b o w.
      pose proof (edenot_agree NX0 E E0a _ HAG S4) as EB. pose proof (edenot_agree NX0 E E0a _ HAG S5) as EV.
      cbn [kentry_ok] in KF, KI. destruct KF as (_ & FF & RF). destruct KI as (_ & FI & RI).
      rewrite (adenot_wa _ _ _ FF) in RF. rewrite (adenot_wa _ _ _ FI) in RI.
      assert (EST : estart E0a (SA (fst e_auxb) (snd e_auxb + 8 * Z.of_nat j)) = AUX + 8 * Z.of_nat j)
        by (unfold estart; cbn [a_base a_off]; rewrite auxb_off in *; lia).
      assert (ES : estart E (SA (fst e_auxb) (snd e_auxb + 8 * Z.of_nat j)) = AUX + 8 * Z.of_nat j)
        by (rewrite <- EST; unfold estart; cbn [a_base a_off]; rewrite EB; reflexivity).
      rewrite ES, EV in RF. rewrite EST in RI.
      pose proof (MainExport.rdn_bytes_at asegs _ 8 (AUX + 8 * Z.of_nat j) _ ltac:(lia) ltac:(unfold MainExport.two64; lia) RF)
        as (_ & _ & BF).
      pose proof (MainExport.rdn_bytes_at ASEGS _ 8 (AUX + 8 * Z.of_nat j) _ ltac:(lia) ltac:(unfold MainExport.two64; lia) RI)
        as (_ & _ & BI).
      assert (Hk : (k < length (word_to_le_bytes 8 (edenot E0a v)))%nat)
        by (first [rewrite length_N_to_le_bytes | rewrite length_le8]; lia).
      specialize (BF k Hk). specialize (BI k Hk).
      destruct (nth_error (word_to_le_bytes 8 (edenot E0a v)) k) as [cb|] eqn:Ec;
        [| apply nth_error_None in Ec; lia].
      unfold Mr in BF, BI.
      rewrite (mrd_restrict_some _ _ _ _ _ BF SRy), (mrd_restrict_some _ _ _ _ _ BI SRy). reflexivity.
    - (* a KBlob: both are the blob's bytes, and the blobs agree (SINV) *)
      destruct a as [b o]. destruct n; cbn [aux_slot_ok] in SK; try discriminate SK. rewrite !andb_true_iff in SK.
      destruct SK as (((S1 & S2) & S3) & S4).
      apply expr_eqb_eq in S1. apply Z.eqb_eq in S2. apply Z.eqb_eq in S3. subst.
      pose proof (edenot_agree NX0 E E0a _ HAG S4) as EB.
      cbn [kentry_ok] in KF, KI. rewrite APS.elenZ_lit in KF, KI by lia.
      destruct KF as (_ & _ & KF3). destruct KI as (_ & _ & KI3).
      specialize (KF3 (Z.of_nat k) ltac:(lia)). specialize (KI3 (Z.of_nat k) ltac:(lia)).
      assert (EST : estart E0a (SA (fst e_auxb) (snd e_auxb + 8 * Z.of_nat j)) = AUX + 8 * Z.of_nat j)
        by (unfold estart; cbn [a_base a_off]; rewrite auxb_off in *; lia).
      assert (ES : estart E (SA (fst e_auxb) (snd e_auxb + 8 * Z.of_nat j)) = AUX + 8 * Z.of_nat j)
        by (rewrite <- EST; unfold estart; cbn [a_base a_off]; rewrite EB; reflexivity).
      rewrite ES, Heb in KF3. rewrite EST in KI3.
      unfold Mr in KF3, KI3.
      apply (mrd_restrict_some' asegs) in KF3. apply (mrd_restrict_some' ASEGS) in KI3.
      unfold wa. rewrite KF3, KI3. reflexivity.
  Qed.

  (* [comment removed for export] *)
  Lemma sinv_usp : forall E M, SINV E M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanPlanSound.APS.uE E e_sp0 = bv_unsigned sp.
  Proof.
    intros E M [HE _].
    transitivity (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanPlanSound.APS.uE E0a e_sp0); [| exact (AsanInit.u_e_sp0 ASAN APH sp brk0 mbase inp draw Hsp Hva Hve LOK)].
    unfold e_sp0, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanPlanSound.APS.uE. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit. cbn [edenot].
    rewrite !HE by (unfold NX0, V_S1, V_S2, V_SP; lia). reflexivity.
  Qed.

  (* [comment removed for export] *)
  Theorem amain_bridge_w : forall (w : bool) (hs : acs),
    s_regs (a_ss hs) = s_regs (a_ss HS_asan2_1) -> pc hs = AMAIN -> a_fd hs = FdStd -> a_brk hs = EVar V_VMBRK ->
    forallb (mjustify (kn hs) (var_ranges (kn hs)) AIMG_LO AIMG_HI) (asan_mem_facts ++ asan_mem_facts_w w) = true ->
    forallb (pjustify (kn hs) (var_ranges (kn hs))) (asan_pure_facts ++ asan_pure_facts_w w) = true ->
    vis_match (var_ranges (kn hs)) (a_vis hs) asan_vis_app = true /\ vis_match (var_ranges (kn hs)) (a_ghost hs) asan_ghost = true ->
    ledger_xmatch (var_ranges (kn hs)) (a_maps hs) asan_ledger = true ->
    windows_xmatch (var_ranges (kn hs)) (a_maps hs) asan_windows = true ->
    a_totsz hs = asan_totsz /\ a_ylo hs = asan_ylo /\ a_eager hs = asan_eager /\ a_abytes hs = asan_abytes ->
    (*                       AT_RANDOM's blob is still known at the handoff *)
    existsb (kentry_eqb atr_entry) (kn hs) = true ->
    (*           : the argv[0] / argv[1] pointer words are still known at the handoff *)
    existsb (kentry_eqb (KWord (SA e_sp0 8) 8 e_str0)) (kn hs) = true ->
    existsb (kentry_eqb (kw_argv1 e_argv1w)) (kn hs) = true ->
    (*            (G1a): every auxv entry is still known at the handoff *)
    forallb (fun K => existsb (kentry_eqb K) (kn hs)) (auxv_kn r ASAN) = true ->
    forall E R FULL mo,
    cs_ok ASEGS ASAN LIM SINV argH fsys E hs R FULL mo ->
    exists ms, cfg_eqv (cfg_of ASEGS R (pc hs) FULL mo) (mkCfg ms mo) /\ amain_at en0 inp ms mo.
  Proof.
    intros w hs Hregs Hpc Hfd Hbrk0 MJ PJ VJ LJ WJ CONSTS HKN HKA0 HKA1 HKX E R FULL mo HC. rewrite Hpc.
    set (V := uev E).
    (* [comment removed for export] *)
    pose proof (co_sinv _ _ _ _ _ _ _ _ _ _ _ HC) as HSINV. pose proof HSINV as [Hev [Hhid Heb]].
    pose proof (sinv_usp E FULL HSINV) as USP.
    pose proof (AsanInit.uE0 ASAN APH sp brk0 mbase inp draw Hsp Hva Hve LOK) as (U0 & U6 & U1 & U2 & U3 & U4 & U5).
    pose proof (AsanInit.uE0_sp ASAN APH sp brk0 mbase inp draw Hsp Hva Hve LOK) as U10.
    pose proof (AsanInit.uE0_L1 ASAN APH sp brk0 mbase inp draw Hva) as U7.
    pose proof (AsanInit.uE0_uid ASAN APH sp brk0 mbase inp draw) as U8.
    pose proof (AsanInit.uE0_hw ASAN APH sp brk0 mbase inp draw) as U9.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanPlanSound.APS.uE in U0, U6, U1, U2, U3, U4, U5, U7, U8, U9, U10. cbn [edenot] in U0, U6, U1, U2, U3, U4, U5, U7, U8, U9, U10.
    assert (PIN : forall n z, (n < 11)%nat -> bv_unsigned (ev E0a n) = z -> V n = z).
    { intros n z Hn Hz. unfold V, uev. rewrite (Hev n) by (unfold NX0; lia). exact Hz. }
    pose proof (PIN 0%nat _ ltac:(lia) U0) as P0. pose proof (PIN 6%nat _ ltac:(lia) U6) as P6.
    pose proof (PIN 1%nat _ ltac:(lia) U1) as P1. pose proof (PIN 2%nat _ ltac:(lia) U2) as P2.
    pose proof (PIN 3%nat _ ltac:(lia) U3) as P3. pose proof (PIN 4%nat _ ltac:(lia) U4) as P4.
    pose proof (PIN 5%nat _ ltac:(lia) U5) as P5. pose proof (PIN 7%nat _ ltac:(lia) U7) as P7.
    pose proof (PIN 8%nat _ ltac:(lia) U8) as P8. pose proof (PIN 9%nat _ ltac:(lia) U9) as P9.
    pose proof (PIN 10%nat _ ltac:(lia) U10) as P10.
    clear U0 U6 U1 U2 U3 U4 U5 U7 U8 U9 U10.
    (*           : V 4 is the new Wblk (the odd-item gap plus 4 per CONFIG_RSEQ pair) *)
    assert (P4w : V 4%nat = Wblk en0 inp) by (rewrite P4; unfold Wblk; destruct (kb_rseq (in_kernel inp)); lia).
    clear P4.
    assert (Hal : bv_unsigned sp mod 16 = 0) by (pose proof Hsp as (_ & _ & H); exact H).
    pose proof (AsanInit.usp_lo sp Hsp) as LO.
    pose proof (AsanInit.usp_hi sp brk0 mbase inp draw Hva Hve LOK) as HI.
    assert (PSP : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat = bv_unsigned sp).
    { rewrite P0, P6, P10. Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia. }
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
    assert (VR : forall n, 0 <= V n < 2 ^ 64) by (intros n; apply uev_range).
    (* [comment removed for export] *)
    pose proof (co_top _ _ _ _ _ _ _ _ _ _ _ HC) as TOP. rewrite USP in TOP.
    assert (ATOP : atop mo = bv_unsigned sp - 8388608) by (unfold atop; rewrite TOP; reflexivity).
    eexists. split; cycle 1.
    { (* [comment removed for export] *)
      exists w, V, FULL. split; [reflexivity|].
      split; [exact VR|].
      split; [repeat split; assumption|].
      (* [comment removed for export] *)
      assert (HIDrom : forall a, APS.hid ASAN argH E hs mo a = true -> seg_rom asegs a = None).
      { intros a Ha. apply (APS.seg_rom_off_hull ASEGS ASAN asan_in_hull).
        unfold APS.hid in Ha. apply orb_prop in Ha as [Ha|Ha].
        - pose proof (AH E a Ha) as Hc. unfold APS.in_hull. cbn [img_lo img_hi ASAN]. unfold CEIL in Hc.
          apply andb_false_iff. right. apply Z.ltb_ge. lia.
        - apply negb_true_iff in Ha. unfold APS.vis in Ha. apply orb_false_iff in Ha as [Ha _]. apply orb_false_iff in Ha as [Ha _]. exact Ha. }
      assert (HULLvis : forall a, AIMG_LO <= bv_unsigned a < AIMG_HI -> APS.hid ASAN argH E hs mo a = false).
      { intros a Ha. apply (APS.hid_hull ASAN asan_hull_ok argH AH). unfold APS.in_hull. cbn [img_lo img_hi ASAN]. unfold AIMG_LO, AIMG_HI in Ha.
        apply andb_true_intro. split; [apply Z.leb_le| apply Z.ltb_lt]; lia. }
      pose proof (export_sound asegs E (APS.hid ASAN argH E hs mo) FULL (kn hs) AIMG_LO AIMG_HI
                    (co_know _ _ _ _ _ _ _ _ _ _ _ HC) HIDrom HULLvis _ _ MJ PJ) as [HMF HPF].
      pose proof (proj1 (Forall_app _ _ _) HMF) as [HMFc _].
      pose proof (proj1 (Forall_app _ _ _) HPF) as [HPFc _].
      split; [exact HMF|]. split; [exact HPF|].
      (* [comment removed for export] *)
      split.
      { intros a b Hab. rewrite a_ro_addr.
        destruct (Z.leb_spec0 (addr! (AddrA.img_lo)) (bv_unsigned a)); [|reflexivity].
        destruct (Z.ltb_spec0 (bv_unsigned a) (addr! (AddrA.seg1_hi))); [|reflexivity].
        exfalso. pose proof (mimg_cover asegs V FULL asan_mem_facts (addr! (AddrA.img_lo)) (addr! (AddrA.seg1_hi)) HMFc ltac:(vm_compute; reflexivity) (bv_unsigned a) ltac:(lia)) as X.
        unfold wa in X. rewrite Z_to_bv_bv_unsigned in X. congruence. }
      (* [comment removed for export] *)
      split.
      { (*           : the window fact is now MWr (e_sp0 - STKW, STKW) (       's common list) *)
        pose proof (mwr_find asegs V FULL asan_mem_facts
                      (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-0x5dc000))) 0x5dc000
                      HMFc ltac:(vm_compute; reflexivity)) as W.
        cbn [zv] in W. fold V in W.
        replace (32768 * V 0%nat + (16 * V 6%nat + 4096 * V 10%nat) + -0x5dc000) with (bv_unsigned sp - A_STKW) in W by (unfold A_STKW; lia).
        cbn [en0 en_sp].
        apply wr_at_stk; [replace (bv_unsigned sp - (bv_unsigned sp - A_STKW)) with 0x5dc000 by (unfold A_STKW; lia); exact W|].
        intros a Ha. unfold A_STKW in Ha. apply ref_find_segment_none; [lia|]. lia. }
      (* [comment removed for export] *)
      split.
      { (*                        the new hidden range: the envp array and the strings are argH0's (SINV), AT_RANDOM's
           16 bytes come from the handoff's blob (         's route, note rnd2) *)
        intros a Ha. rewrite launch_mem_FULL0.
        pose proof (AsanInit.W_range sp inp draw) as WR.
        pose proof (AsanInit.len_av sp inp draw Hva) as LA. pose proof (AsanInit.len_ev sp inp draw Hve) as LE.
        pose proof (AsanInit.SB_lo sp brk0 mbase inp draw LOK) as SBL.
        pose proof (AsanInit.SB_hi sp inp draw Hva) as SBH.
        pose proof (AsanInit.rnd_eq sp inp draw) as RE.
        pose proof (bv_unsigned_in_range _ (ed_top draw)) as TOPR. change (bv_modulus 64) with (2 ^ 64) in TOPR.
        unfold hidden_arg in Ha. cbn [en0 en_sp en_draw] in Ha. cbv zeta in Ha.
        destruct Ha as [Ha|[Ha|Ha]].
        - apply Hhid. unfold argH0. cbv zeta. rewrite wa_unsigned by lia.
          apply orb_true_intro. left. apply andb_true_intro; split; first [apply Z.leb_le; lia | apply Z.ltb_lt; lia].
        - assert (Hin : In atr_entry (kn hs)).
          { apply existsb_exists in HKN as [K0 [Hk Heq]]. apply kentry_eqb_eq in Heq. subst K0. exact Hk. }
          pose proof (proj1 (Forall_forall _ _) (co_know _ _ _ _ _ _ _ _ _ _ _ HC) _ Hin) as KO.
          unfold atr_entry in KO. cbn [kentry_ok] in KO. destruct KO as (_ & _ & KB).
          rewrite APS.elenZ_lit in KB by lia.
          assert (HAG : env_agree NX0 E E0a) by (split; [exact Hev | exact Heb]).
          assert (EST : estart E (SA (fst e_atrb) (snd e_atrb)) = estart E0a (SA (fst e_atrb) (snd e_atrb))).
          { unfold estart; cbn [a_base a_off]. f_equal. f_equal. apply (edenot_agree NX0); [exact HAG | vm_compute; reflexivity]. }
          rewrite EST, (AsanInit.atr_estart ASAN APH sp brk0 mbase inp draw Hsp Hva Hve LOK) in KB.
          set (RA := InitMem.rnd_addr (kb_rseq (in_kernel inp)) sp (in_argv inp) (in_envp inp)) in *.
          specialize (KB (a - RA) ltac:(lia)).
          pose proof (AsanInit.rnd_wrap ASEGS ASAN APH sp brk0 mbase inp draw Hsp Hva Hve LOK (a - RA) ltac:(lia)) as RW.
          fold RA in RW.
          replace (RA + (a - RA)) with a in KB, RW by lia.
          unfold Mr, mrestrict in KB. destruct (hid _ _ _ _ _ (Z_to_bv 64 a)); [discriminate KB|].
          rewrite Heb in KB. unfold AsanInit.E0, AsanInit.blobs0 in KB. cbn [eb] in KB. rewrite Nat.eqb_refl in KB.
          unfold wa. rewrite KB, RW. reflexivity.
        - apply Hhid. unfold argH0. cbv zeta. rewrite wa_unsigned by lia.
          apply orb_true_intro. right. apply andb_true_intro; split; first [apply Z.leb_le; lia | apply Z.ltb_lt; lia]. }
      (* [comment removed for export] *)
      pose proof (var_ranges_sound ASEGS E _ (kn hs) (co_know _ _ _ _ _ _ _ _ _ _ _ HC)) as HVR.
      destruct VJ as [VJa VJg].
      pose proof (vis_match_sound E _ _ _ HVR VJa) as HVISa. pose proof (vis_match_sound E _ _ _ HVR VJg) as HVISg.
      pose proof (Forall2_app HVISa HVISg) as HVIS. change (asan_vis_app ++ asan_ghost) with asan_vis in HVIS.
      pose proof (ledger_den_sound E _ HVR _ _ _ LJ (co_maps _ _ _ _ _ _ _ _ _ _ _ HC)) as HLD.
      pose proof (ledger_kinds_sound E _ HVR _ _ mo LJ (co_none _ _ _ _ _ _ _ _ _ _ _ HC) (co_kinds _ _ _ _ _ _ _ _ _ _ _ HC)) as HKD.
      pose proof (windows_sound E _ HVR _ _ mo WJ (co_win _ _ _ _ _ _ _ _ _ _ _ HC)) as HWIN.
      fold V in HLD, HKD, HWIN.
      (* [comment removed for export] *)
      split.
      { pose proof (pvranges_sound V asan_pure_facts VR HPFc) as HVRp.
        assert (CLRv : forallb (shad_clear (pvranges asan_pure_facts) asan_pure_facts) asan_vis_app = true) by (vm_compute; reflexivity).
        assert (CLRg : forallb (shad_clear (pvranges asan_pure_facts) asan_pure_facts) asan_ghost = true) by (vm_compute; reflexivity).
        assert (Elow : In (LMap (ZLit 0x7fff7000) 0x10000000 KRWLAZY) asan_ledger) by (cbn; tauto).
        assert (Ehigh : In (LMap (ZLit 0x2008fff7000) 0xdfff0001000 KRWLAZY) asan_ledger) by (cbn; tauto).
        intros a Hsh Hnv.
        assert (Ha : 0 <= a < 2 ^ 64) by (unfold ashadow in Hsh; lia).
        assert (Ua : bv_unsigned (wa a) = a) by (apply wa_unsigned; exact Ha).
        (* [comment removed for export] *)
        assert (KL : ~ MainExport.in_ivs a (vm_noaccess (m_vmmaps mo)) /\ page_in_ranges (page_base (wa a)) (m_vm_lazy mo) = true
                     /\ APS.in_ivs a (vm_maps (m_vmmaps mo)) = true).
        { destruct Hsh as [Hsh|Hsh].
          - pose proof (proj1 (Forall_forall _ _) HKD _ Elow) as K. cbn [lentry_kind_ok zv] in K.
            destruct (K (wa a) ltac:(rewrite Ua; lia)) as [K1 K2]. rewrite Ua in K1. split; [exact K1|]. split; [exact K2|].
            apply (proj2 (in_ivs_APS _ _)). exists (wa 0x7fff7000, wa 0x10000000). split; [exact (ledger_den_In V _ _ _ _ _ HLD Elow)|].
            cbn [fst snd]. rewrite !wa_unsigned by lia. lia.
          - pose proof (proj1 (Forall_forall _ _) HKD _ Ehigh) as K. cbn [lentry_kind_ok zv] in K.
            destruct (K (wa a) ltac:(rewrite Ua; lia)) as [K1 K2]. rewrite Ua in K1. split; [exact K1|]. split; [exact K2|].
            apply (proj2 (in_ivs_APS _ _)). exists (wa 0x2008fff7000, wa 0xdfff0001000). split; [exact (ledger_den_In V _ _ _ _ _ HLD Ehigh)|].
            cbn [fst snd]. rewrite !wa_unsigned by lia. lia. }
        destruct KL as (Kna & Klz & Kmap).
        assert (HSS : exists s, In s ASHADOWS /\ fst s <= a < snd s).
        { destruct Hsh as [Hsh|Hsh]; [exists (0x7fff7000, 0x8fff7000) | exists (0x2008fff7000, 0x10007fff8000)]; cbn; split; auto; lia. }
        apply (co_zero _ _ _ _ _ _ _ _ _ _ _ HC (wa a)); rewrite ?Ua.
        - (* [comment removed for export] *)
          unfold APS.hid. apply orb_true_intro. right. apply negb_true_iff. unfold APS.vis. rewrite Ua.
          rewrite Klz. cbn [negb].
          replace (APS.in_hull ASAN a) with false.
          2:{ symmetry. unfold APS.in_hull. cbn [img_lo img_hi ASAN]. apply andb_false_iff. right. apply Z.ltb_ge. unfold ashadow in Hsh. lia. }
          replace (atop mo <=? a) with false by (symmetry; apply Z.leb_gt; rewrite ATOP; unfold ashadow in Hsh; lia).
          cbn [orb]. replace (APS.in_allow ASAN E hs a) with false; [destruct (APS.in_ivs _ _ && _)%bool; reflexivity|].
          symmetry. unfold APS.in_allow. apply orb_false_intro.
          + (* [comment removed for export] *)
            unfold APS.in_vis. apply Bool.not_true_iff_false. intros X. apply existsb_exists in X as (p & Hp & Xp).
            apply andb_prop in Xp as [X1 X2]. apply Z.leb_le in X1. apply Z.ltb_lt in X2.
            destruct (Forall2_In_l _ _ _ _ HVISa Hp) as (bn & Hbn & E1 & E2 & E3). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanPlanSound.APS.uE in X1, X2. rewrite ?E1, ?E2 in X1; rewrite ?E1, ?E2 in X2. fold V in X1, X2.
            apply (shad_clear_sound V _ asan_pure_facts bn a HVRp HPFc (proj1 (forallb_forall _ _) CLRv bn Hbn) HSS). lia.
          + (* [comment removed for export] *)
            unfold APS.in_sh. apply Bool.not_true_iff_false. intros X. apply existsb_exists in X as (p & Hp & Xp).
            apply andb_prop in Xp as [X1 X2]. apply Z.leb_le in X1. apply Z.ltb_lt in X2. unfold APS.sh_lo, APS.sh_hi, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanPlanSound.APS.uE in X1, X2.
            destruct (Forall2_In_l _ _ _ _ HVISa Hp) as (bn & Hbn & E1 & E2 & E3). rewrite ?E1, ?E2 in X1; rewrite ?E1, ?E2 in X2. fold V in X1, X2.
            apply Hnv. exists bn. split; [exact Hbn|]. change (shadow_off ASAN) with ASHOFF in X1, X2. lia.
        - exact Kmap.
        - apply Bool.not_true_iff_false. intros X. apply Kna. apply (proj1 (in_ivs_APS _ _)). exact X.
        - exact Klz.
        - (* [comment removed for export] *)
          unfold APS.in_ghost. apply Bool.not_true_iff_false. intros X. apply existsb_exists in X as (p & Hp & Xp).
          apply andb_prop in Xp as [X1 X2]. apply Z.leb_le in X1. apply Z.ltb_lt in X2. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanPlanSound.APS.uE in X1, X2.
          destruct (Forall2_In_l _ _ _ _ HVISg Hp) as (bn & Hbn & E1 & E2 & E3). rewrite ?E1, ?E2 in X1; rewrite ?E1, ?E2 in X2. fold V in X1, X2.
          apply (shad_clear_sound V _ asan_pure_facts bn a HVRp HPFc (proj1 (forallb_forall _ _) CLRg bn Hbn) HSS). lia. }
      (* [comment removed for export] *)
      (*           : the argv pointer cells, from the knowledge's KWord entries (AsanInit.argv0_word_ok / _1) *)
      split; cycle 1.
      { split; [| exact (auxv_cells_kn E hs R FULL mo HC HKX)].   (*            (G1a): the auxv cells *) assert (HAG : env_agree NX0 E E0a) by (split; [exact Hev | exact Heb]).
        pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ HC) as KOK.
        pose proof HKA0 as HKA0'. apply existsb_exists in HKA0' as [Ka [Hka Eqa]]. apply kentry_eqb_eq in Eqa. subst Ka.
        pose proof HKA1 as HKA1'. apply existsb_exists in HKA1' as [Kb [Hkb Eqb]]. apply kentry_eqb_eq in Eqb. subst Kb.
        pose proof (proj1 (Forall_forall _ _) KOK _ Hka) as K0.
        pose proof (proj1 (Forall_forall _ _) KOK _ Hkb) as K1.
        pose proof USP as USP'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanPlanSound.APS.uE in USP'.
        cbn [kentry_ok] in K0. destruct K0 as (_ & _ & RD0).
        unfold kw_argv1 in K1. cbn [kentry_ok] in K1. destruct K1 as (_ & _ & RD1).
        rewrite AsanInit.adenot_SA, USP' in RD0, RD1.
        assert (A0 : edenot E e_str0 = edenot E0a e_str0) by (apply (edenot_agree NX0); [exact HAG | vm_compute; reflexivity]).
        assert (A1 : edenot E e_argv1w = edenot E0a e_argv1w) by (apply (edenot_agree NX0); [exact HAG | vm_compute; reflexivity]).
        rewrite A0, <- (AsanInit.AP_nth0 ASAN APH sp brk0 mbase inp draw Hsp Hva Hve LOK) in RD0.
        rewrite A1, <- ap_nth1 in RD1.
        unfold Mr in RD0, RD1.
        pose proof (MainExport.rdn_MR _ _ _ HIDrom 8 _ _ RD0) as RF0.
        pose proof (MainExport.rdn_MR _ _ _ HIDrom 8 _ _ RD1) as RF1.
        unfold argv_cells. cbn [en0 en_sp en_draw]. split.
        - exact (MainExport.rdn_bytes_at _ _ 8 (bv_unsigned sp + 8) _ ltac:(lia) ltac:(unfold MainExport.two64; lia) RF0).
        - exact (MainExport.rdn_bytes_at _ _ 8 (bv_unsigned sp + 16) _ ltac:(lia) ltac:(unfold MainExport.two64; lia) RF1). }
      pose proof (allowA_allow_of ASAN E _ _ HVIS) as HAL. change (shadow_off ASAN) with ASHOFF in HAL. change (flat_map (allow1 ASAN E) (a_vis hs ++ a_ghost hs)) with (allowA ASAN E hs) in HAL.
      fold V in HAL.
      pose proof CONSTS as (Ct & Cy & Ce & Ca).
      assert (USPW : vm_init_sp (m_vmmaps mo) = sp) by (apply bv_eq; exact TOP).
      destruct HC. cbn [en0 en_sp]. rewrite Hfd in co_fds0. rewrite Hbrk0 in co_brk0.
      constructor.
      + exact co_halt0.
      + exact co_fds0.
      + exact co_fs0.
      + exact co_res0.
      + exact co_limit0.
      + rewrite co_brk0. cbn [edenot]. symmetry. apply Z_to_bv_bv_unsigned.
      + rewrite co_brk0 in co_sbrk0. cbn [edenot] in co_sbrk0. exact co_sbrk0.
      + exact USPW.
      + split; [exact LO|]. split; [lia| exact Hal].
      + exact HLD.
      + exact HKD.
      + apply seps_ivs_sep. exact co_seps0.
      + eapply Forall_impl; [|exact co_bounds0]. cbv beta. intros iv (B1 & B2 & B3 & B4 & B5 & B6).
        unfold hull_clear in B5. cbn [img_lo img_hi ASAN] in B5. rewrite ATOP in B6. unfold AIMG_LO, AIMG_HI. repeat split; assumption.
      + eapply Forall_impl; [|exact co_lazyb0]. cbv beta. intros iv (B5 & B6).
        unfold hull_clear in B5. cbn [img_lo img_hi ASAN] in B5. rewrite ATOP in B6. unfold AIMG_LO, AIMG_HI. split; assumption.
      + destruct co_wf0 as (_ & Wn & _). apply Forall_forall. intros iv Hiv. exact (Wn iv Hiv).
      + intros z Hz. apply (proj1 (in_ivs_APS _ _)). apply co_nasub0. apply (proj2 (in_ivs_APS _ _)). exact Hz.
      + rewrite <- Ct. exact co_totsz0.
      + rewrite <- Ce. exact co_eager0.
      + rewrite <- Ca, <- HAL. exact co_abytes0.
      + rewrite <- HAL. apply (Z.le_trans _ (asan_eager + asan_abytes));
          [apply Z.add_le_mono; [rewrite <- Ce; exact co_eager0 | rewrite <- Ca; exact co_abytes0] | vm_compute; discriminate].
      + rewrite <- HAL. exact (APS.A_wf_allowA ASAN E hs).
      + exact (minv_nodup _ _ co_minv0).
      + intros p Hp. split; [exact (minv_aligned _ _ co_minv0 p Hp)|]. split; [exact (minv_lazy _ _ co_minv0 p Hp)|].
        rewrite <- HAL. apply page_allowedb_aallowed. exact (minv_allowed _ _ co_minv0 p Hp).
      + exact co_napos0.
      + intros z Hz. apply (proj1 (in_ivs_APS _ _)). apply co_lzsub0. apply (proj2 (in_ivs_APS _ _)). exact Hz.
      + exact co_lzal0.
      + exact HWIN.
      + exact co_mres0.
      + exact co_vdso0.
      + exact co_cwd0.
      + exact co_chan0.
      + exact co_mbase0.   (*            (     ) *) }
    - (* [comment removed for export] *)
      unfold cfg_of. split; [|reflexivity]. cbn [cfg_ms].
      split; [| split; [apply regs_eqv_refl| repeat split; reflexivity]].
      cbn [ms_regs AS.PropExec.mkst MS].
      intros r Hr. destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RegsEquiv.reg_of_nat r) as (n & -> & Hn).
      pose proof (is_x0_of_nat n Hn Hr) as Hn1.
      rewrite (regs_ok_nth E _ R (co_regs _ _ _ _ _ _ _ _ _ _ _ HC) n Hn1). rewrite reg_get_mkR by exact Hn1. rewrite Hregs.
      destruct n as [|n]; [cbv in Hr; discriminate|].
      cbn [en0 en_sp].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; reflexivity |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; erewrite <- (zexp_of_sound E) by reflexivity; cbn [zv]; fold V; unfold AMAIN, ARA, AGP, ATP; f_equal; lia |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; reflexivity |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; reflexivity |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; symmetry; apply Z_to_bv_bv_unsigned |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; symmetry; apply Z_to_bv_bv_unsigned |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; symmetry; apply Z_to_bv_bv_unsigned |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; erewrite <- (zexp_of_sound E) by reflexivity; cbn [zv]; fold V; unfold AMAIN, ARA, AGP, ATP; f_equal; lia |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; erewrite <- (zexp_of_sound E) by reflexivity; cbn [zv]; fold V; unfold AMAIN, ARA, AGP, ATP; f_equal; lia |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; erewrite <- (zexp_of_sound E) by reflexivity; cbn [zv]; fold V; unfold AMAIN, ARA, AGP, ATP; f_equal; lia |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; erewrite <- (zexp_of_sound E) by reflexivity; cbn [zv]; fold V; unfold AMAIN, ARA, AGP, ATP; f_equal; lia |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; erewrite <- (zexp_of_sound E) by reflexivity; cbn [zv]; fold V; unfold AMAIN, ARA, AGP, ATP; f_equal; lia |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; reflexivity |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; symmetry; apply Z_to_bv_bv_unsigned |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; symmetry; apply Z_to_bv_bv_unsigned |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; symmetry; apply Z_to_bv_bv_unsigned |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; symmetry; apply Z_to_bv_bv_unsigned |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; reflexivity |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; erewrite <- (zexp_of_sound E) by reflexivity; cbn [zv]; fold V; unfold AMAIN, ARA, AGP, ATP; f_equal; lia |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; reflexivity |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; reflexivity |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; reflexivity |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; reflexivity |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; reflexivity |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; reflexivity |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; reflexivity |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; reflexivity |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; symmetry; apply Z_to_bv_bv_unsigned |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; symmetry; apply Z_to_bv_bv_unsigned |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; symmetry; apply Z_to_bv_bv_unsigned |].
      destruct n as [|n]; [ cbn [nth HS_asan2_1 a_ss s_regs rvar]; symmetry; apply Z_to_bv_bv_unsigned |].
      lia.
  Qed.

  (* [comment removed for export] *)
  (*                        holes 1 and 2 of the stage-2 map AHC.HS2 r (       's asan_hs2 r h; 11-15: HS_asan2_1 / _2) *)
  Theorem amain_bridge_1 : forall E R FULL mo,
    cs_ok ASEGS ASAN LIM SINV argH fsys E (asan_hs2 r 1) R FULL mo ->
    exists ms, cfg_eqv (cfg_of ASEGS R (pc (asan_hs2 r 1)) FULL mo) (mkCfg ms mo) /\ amain_at en0 inp ms mo.
  Proof.
    pose proof (or_introl (B := 1%nat = 2%nat) (eq_refl 1%nat)) as H1.
    exact (amain_bridge_w true (asan_hs2 r 1) (hs2_regs r 1 H1) (hs2_pc r 1 H1) (hs2_fd r 1 H1) (hs2_brk r 1 H1)
             (asan_mem_facts_justified_w1 r) (asan_pure_facts_justified_w1 r)
             (asan_vis_justified_w1 r) (asan_ledger_justified_w1 r) (asan_windows_justified_w1 r) (asan_consts_w1 r)
             (hs2_atr r 1 H1) (hs2_argv0 r 1 H1) (hs2_argv1 r 1 H1) (hs2_auxv r 1 H1)).
  Qed.
  Theorem amain_bridge_2 : forall E R FULL mo,
    cs_ok ASEGS ASAN LIM SINV argH fsys E (asan_hs2 r 2) R FULL mo ->
    exists ms, cfg_eqv (cfg_of ASEGS R (pc (asan_hs2 r 2)) FULL mo) (mkCfg ms mo) /\ amain_at en0 inp ms mo.
  Proof.
    pose proof (or_intror (A := 2%nat = 1%nat) (eq_refl 2%nat)) as H2.
    exact (amain_bridge_w false (asan_hs2 r 2) (hs2_regs r 2 H2) (hs2_pc r 2 H2) (hs2_fd r 2 H2) (hs2_brk r 2 H2)
             (asan_mem_facts_justified_w2 r) (asan_pure_facts_justified_w2 r)
             (asan_vis_justified_w2 r) (asan_ledger_justified_w2 r) (asan_windows_justified_w2 r) (asan_consts_w2 r)
             (hs2_atr r 2 H2) (hs2_argv0 r 2 H2) (hs2_argv1 r 2 H2) (hs2_auxv r 2 H2)).
  Qed.
  Theorem amain_bridge_h : forall h ch, AHC.HS2 r h = Some ch -> forall E R FULL mo,
    cs_ok ASEGS ASAN LIM SINV argH fsys E ch R FULL mo ->
    exists ms, cfg_eqv (cfg_of ASEGS R (pc ch) FULL mo) (mkCfg ms mo) /\ amain_at en0 inp ms mo.
  Proof.
    intros h ch Hh. destruct (hs2_some r h ch Hh) as [[-> | ->] ->]; [exact amain_bridge_1 | exact amain_bridge_2].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Variable T : TSet.
  Hypothesis T_nil : T [].
  (*                       (       's run-segment boot): main runs over the run's segments (the image and the vDSO
     pair) with the run's ROM; amain_at keeps the image ROM, msrom puts the run's *)
  Hypothesis MAINA : forall ms mo, amain_at en0 inp ms mo ->
    srealizes (run_segments asegs inp sp mbase) (mkCfg (msrom (seg_rom (run_segments asegs inp sp mbase)) ms) mo) T.

  Theorem asan_main_boot_lim : forall lim, AsanInit.LIMIT <= lim ->
    srealizes (run_segments asegs inp sp mbase)
      (init_config (run_segments asegs inp sp mbase) Tgt_checksum_fuzzer_dsl_asan.M.init_pc a_phdrs sp brk0 mbase draw lim inp) T.
  Proof.
    intros lim Hlim. change asegs with ASEGS. change a_phdrs with APH.
    apply (asan_boot sp brk0 mbase inp draw lim Hlim Hsp Hbrk Hmb Hva Hve VLAUNCH LOK Huid Hhw (fun _ _ => T)).
    - intros; reflexivity.
    - intros; exact T_nil.
    - intros h ch Hh E R FULL mo HC.
      destruct (amain_bridge_h h ch Hh E R FULL mo HC) as (ms & Heqv & Hat).
      apply (srealizes_eqv (ASEGS ++ vdso_segments (in_kernel inp) sp mbase)
               (mkCfg (msrom (seg_rom (ASEGS ++ vdso_segments (in_kernel inp) sp mbase)) ms) mo) T (MAINA ms mo Hat)).
      apply cfg_eqv_sym.
      change (cfg_of (ASEGS ++ vdso_segments (in_kernel inp) sp mbase) R (pc ch) FULL mo)
        with (mkCfg (msrom (seg_rom (ASEGS ++ vdso_segments (in_kernel inp) sp mbase)) (cfg_ms (cfg_of ASEGS R (pc ch) FULL mo))) mo).
      apply cfg_eqv_msrom. exact Heqv.
  Qed.

  (* [comment removed for export] *)
  Theorem asan_main_boot :
    srealizes (run_segments asegs inp sp mbase)
      (init_config (run_segments asegs inp sp mbase) Tgt_checksum_fuzzer_dsl_asan.M.init_pc a_phdrs sp brk0 mbase draw target_alloc_limit inp) T.
  Proof. apply asan_main_boot_lim. vm_compute. discriminate. Qed.
End Bridge.

(*                        the launch block for a general entry (A_j2pStack's argv strings and bounds), read through
   AsanInit's Lib/InitMem pieces *)
Lemma launch_mem_eq : forall sp brk0 mbase draw inp,
  launch_mem (mkEntry sp brk0 mbase draw) inp = AsanInit.FULL0 ASAN APH sp mbase inp draw.
Proof. intros. unfold launch_mem, AsanInit.FULL0, AsanInit.entry0. cbn [en_sp en_mmap_base en_draw]. rewrite entry_pc. reflexivity. Qed.

Lemma launch_strings : forall en inp, valid_sp (en_sp en) -> valid_argv (in_argv inp) -> valid_envp (in_envp inp) ->
  entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp ->
  bytes_at asegs (launch_mem en inp) (InitMem.str_base (ed_top (en_draw en)) (in_argv inp) (in_envp inp) (in_execfn inp))
    (flatten_strings (in_argv inp))
  /\ exists img, bytes_at asegs (launch_mem en inp) (bv_unsigned (en_sp en)) img
       /\ Z.of_nat (length img) = bv_unsigned (ed_top (en_draw en)) - bv_unsigned (en_sp en).
Proof.
  intros [sp brk0 mbase draw] inp Hsp Hva Hve LOK. cbn [en_sp en_brk en_mmap_base en_draw] in *.
  rewrite launch_mem_eq. split.
  - destruct (AsanInit.pieces ASEGS ASAN APH sp brk0 mbase inp draw Hsp LOK) as (_ & _ & _ & _ & _ & P5 & _). exact P5.
  - exists (entry_stack_image inp mbase APH (AsanInit.entry0 ASAN) sp draw). split.
    + apply (AsanInit.img_bytes ASEGS ASAN APH sp brk0 mbase inp draw); assumption.
    + apply (AsanInit.img_len ASAN APH sp brk0 mbase inp draw); assumption.
Qed.

Lemma launch_bounds : forall en inp, valid_sp (en_sp en) -> valid_argv (in_argv inp) -> valid_envp (in_envp inp) ->
  entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp ->
  bv_unsigned (en_sp en) + 8 * Z.of_nat (length (in_argv inp)) + 8 * Z.of_nat (length (in_envp inp)) + 472
    <= InitMem.str_base (ed_top (en_draw en)) (in_argv inp) (in_envp inp) (in_execfn inp)
  /\ InitMem.str_base (ed_top (en_draw en)) (in_argv inp) (in_envp inp) (in_execfn inp) + total_arg_bytes (in_argv inp) + 9
     <= bv_unsigned (ed_top (en_draw en))
  /\ bv_unsigned (ed_top (en_draw en)) <= 2 ^ 47
  /\ 0x7fff80000000 <= bv_unsigned (en_sp en)
  /\ 1 <= Z.of_nat (length (in_argv inp)) <= 1024.
Proof.
  intros [sp brk0 mbase draw] inp Hsp Hva Hve LOK. cbn [en_sp en_brk en_mmap_base en_draw] in *.
  pose proof (AsanInit.SB_lo sp brk0 mbase inp draw LOK) as S1.
  pose proof (AsanInit.W_range sp inp draw) as WR.
  pose proof (AsanInit.TOP_hi sp brk0 mbase inp draw LOK) as T1. unfold sp_window_hi in T1.
  pose proof (AsanInit.usp_lo sp Hsp) as U1.
  pose proof (AsanInit.len_av sp inp draw Hva) as LA.
  pose proof (InitMem.total_arg_bytes_nonneg (in_envp inp)) as TE.
  assert (S2 : InitMem.str_base (ed_top draw) (in_argv inp) (in_envp inp) (in_execfn inp) + total_arg_bytes (in_argv inp) + 9
               <= bv_unsigned (ed_top draw)).
  { unfold InitMem.str_base. rewrite InitMem.lsb_eq. lia. }
  change (2 ^ 47) with 140737488355328. repeat split; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(*                        the run's segment list of an entry (=                          A_RUNSEGS) *)
Definition runsegs (inp : ProcInput) (en : ExecEntry) : list Segment := run_segments asegs inp (en_sp en) (en_mmap_base en).

(*                        the run-segment start-up (       ) at any limit from AsanInit.LIMIT up: from main's entry
   over the run's segments to the run from the launch *)
Theorem asan_side_srz_lim : forall (T : tfam) (lim : Z), AsanInit.LIMIT <= lim ->
  (forall en inp, valid_entry (mkImage asegs a_init_pc a_phdrs) en inp -> valid_input_either inp ->
      T inp en [] /\ forall ms mo, amain_at en inp ms mo ->
        srealizes (runsegs inp en) (mkCfg (msrom (seg_rom (runsegs inp en)) ms) mo) (T inp en)) ->
  forall en inp, valid_entry (mkImage asegs a_init_pc a_phdrs) en inp -> valid_input_either inp ->
    srealizes (runsegs inp en)
      (init_config (runsegs inp en) a_init_pc a_phdrs (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp) (T inp en).
Proof.
  intros T lim Hlim HT. intros [sp brk0 mbase draw] inp Hv Hi.
  destruct (HT _ _ Hv Hi) as [Tnil MAINA].
  rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hi) in Hv.
  destruct Hv as (Hsp & Hbrk & Hmb & _ & LOK).
  destruct (vie_parts inp Hi) as (Hva & Hve & VL & Huid & Hhw).
  unfold runsegs in *. cbn [en_sp en_brk en_mmap_base en_draw] in *.
  exact (asan_main_boot_lim sp brk0 mbase inp draw Hsp Hbrk Hmb Hva Hve VL LOK Huid Hhw _ Tnil MAINA lim Hlim).
Qed.

(*                        RESTORED on the run-segment start-up (TopLevelGenU2.side_ok_of_srealizes_run): the ASan
   image's side at target_alloc_limit, from main's entry over the run's segments *)
Theorem asan_side_ok : forall T : tfam,
  (forall en inp, valid_entry (mkImage asegs a_init_pc a_phdrs) en inp -> valid_input_either inp ->
      T inp en [] /\ forall ms mo, amain_at en inp ms mo ->
        srealizes (runsegs inp en) (mkCfg (msrom (seg_rom (runsegs inp en)) ms) mo) (T inp en)) ->
  side_ok asegs a_init_pc a_phdrs target_alloc_limit T.
Proof.
  intros T HT. apply side_ok_of_srealizes_run. intros en inp Hv Hi.
  exact (asan_side_srz_lim T target_alloc_limit ltac:(vm_compute; discriminate) HT en inp Hv Hi).
Qed.
