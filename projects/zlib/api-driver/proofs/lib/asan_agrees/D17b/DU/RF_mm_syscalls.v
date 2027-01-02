(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]


























 *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac ITree Nodes SysStep Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import MM_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require Import DUImg F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_RF_mm_syscalls () := KReplay.lz_vm "##YbI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic2or!s@;eq00K!sx?2!sD=8positive!sKI1!sKG3C!tu73not!tt@1C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib5ITree4implI!shZNodes4node00C:!sjT4D17b2DU5DUImg5psegsC!tY_7at_nodeI:!v0^3Exc3exc00!v5Z6Decode7brk_ans00!wg`5enodeK!whe8C!uEadec_brk!uCbpostI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state!vu\6MState2MS!uA[Frame3mkRC45stdpp9bitvector;definitions7Z_to_bv!}t>N02!tSV6Common;MM_syscalls!z'$resC56Stdlib6ZArith6BinInt1Z3addK!#3f09Datatypes6option02I!uG@2bv!w<X!t~;mem!wIZ8PropExec7seg_rom!#6978eq_ind_r!zr`:impl_!}<$!snZ7SysStep9evt_ecall!#:/73and!#33a4respI!xUC0!xwD!#9JZ4Exec3evt!u<anretK!zID1!}5AD!}5&_obligation_1K!#>H:1C!#4CX:fetch_word!w><4bool!w<>!sF%!tP[8is!yk%K!yk<1!#6%`5MSsvcK!tm:5!t]$7Prelude4tree02!sSO!uo<!sS3get!sQA3Sem2w0!vgZ>ms_svc_pending!t9E7reg_!tc>!t>B7ms_regs!w~84True!#Cb\!#>6$areg!#>4`<!#>4%_Some!#Gm9x!#H/3!{A-list!sF?prod!sF>3nat00K!w#J5!zm$=S!#9[$Effect01K!tkA1!v@a8zeros_of!sma=brk_new_pagesI!ugP7MemCopy!#AI\!#Ci%eff0_ciK!sla!#Fv&!#5#K3Run;apply_!vk$!wwB2K!ydA!x?[3Mem2wa!#4<H9bvmap_set!#9|@6bv_add!v%O<!v%%writes!s_Vunmaps!#8A`;lit_add_lit!#B:76!#B:$!#>f^8evt_don!#B5b?!um%mem!yU%!sub:nret_MSsvc!spb>!tg,none!|ej2C<!snT!#Sp&>RF_mm!#HT+CANSEC18BRKNODES9r!#Jf$gs".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* If a file importing Spec/MallocCtrl (sets Keyed Unification) replays these proofs, it needs
   [Local Unset Keyed Unification] (see the cjson note). *)
Local Unset Keyed Unification.

(* ================================================================= *)
(** ** __munmap (ref        ) *)
(* ================================================================= *)

Section CANSEC1. Context {rc : runConstT}.
Definition rmunmap_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (A L : Z) (errv : word) (lo : Z) (m : word -> option byte) (a : range_ans) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (munmap_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4); (A, A + mmap_len L)]%Z m m'
    /\ (match a with RgDone true => True | _ => wmono psegs m m' end)
    /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' (errno_addr tp) [C4 (rg_errno a errv)]
    /\ match a with RgErr e => (1 <= e <= 4095)%Z | _ => True end.

Lemma rmunmap_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (A L : Z) (errv : word) (lo : Z),
  stk psegs m lo (bv_unsigned sp) ->
  rw_cells psegs m (errno_addr tp) [C4 errv] ->
  mem_inv psegs m ->
  a0 = Z_to_bv 64 A -> a1 = Z_to_bv 64 L ->
  (0 < A)%Z -> (A + mmap_len L <= 2^64)%Z -> (0 < L < 2^64)%Z ->
  (lo <= bv_unsigned sp - 48)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (A + mmap_len L <= lo \/ bv_unsigned sp <= A)%Z ->
  (A + mmap_len L <= errno_addr tp \/ errno_addr tp + 4 <= A)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl psegs (at_node psegs) (enode (NMunmap A L) (dec_munmap A L))
       (epost (rmunmap_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc A L errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 rmunmap_entry) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros ST ERR MI -> -> A0 AL L0 LO SEP1 SEP2 SEP3 TP.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4); (A, A + mmap_len L)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (mmap_len_ge L) as ML.
  unfold rmunmap_entry. apply impl_enode.
  carve_frame 32%nat ST.
  do 6 step. (* prologue + mv s0,a1; mv s1,a0 *)
  step. step. (* jal __vm_wait ; ret *)
  do 3 step. (* li a7; mv a0,s1; mv a1,s0 *)
  step_ecall.
  split. { at_node_solve. }
  intros rsp ans Hdec. pose proof (dec_munmap_Some _ _ _ _ Hdec) as [ci D]. clear Hdec.
  destruct ans as [e|[|]].
  - destruct D as [-> He]. sys_nret.
    step. call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_errno_ret in * by lia.
    step. step. step. step. step. step. release_frame FR ST (bv_unsigned sp).
    unfold rmunmap_post, munmap_ret, rg_errno. finish; lia.
  - rewrite D. sys_nret.
    step. call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_lit in * by lia.
    step. try rewrite sextw_small by lia. step. step. step. step. step. release_frame FR ST (bv_unsigned sp).
    unfold rmunmap_post, munmap_ret, rg_errno. finish; exact I.
  - rewrite D. sys_nret.
    step. call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_lit in * by lia.
    step. try rewrite sextw_small by lia. step. step. step. step. step. release_frame FR ST (bv_unsigned sp).
    unfold rmunmap_post, munmap_ret, rg_errno. finish; exact I.
Qed.

Lemma rmprotect_args : forall A L, (A mod 4096 = 0)%Z -> (L mod 4096 = 0)%Z -> (0 <= A)%Z -> (0 <= L)%Z -> (A + L + 4096 <= 2^64)%Z ->
  Z_to_bv 64 (Z.land 18446744073709547520 (bv_unsigned (Z_to_bv 64 A))) = Z_to_bv 64 A
  /\ Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (Z.land (bv_unsigned (Z_to_bv 64 (A + L + 4095))) 18446744073709547520))
                 - bv_unsigned (Z_to_bv 64 (Z.land 18446744073709547520 (bv_unsigned (Z_to_bv 64 A))))) = Z_to_bv 64 L.
Proof.
  intros A L HA HL A0 L0 B. rewrite (Z.land_comm 18446744073709547520).
  rewrite (unsigned_lit A), (unsigned_lit (A + L + 4095)) by lia. rewrite !land_m4096 by lia.
  assert (E1 : (A - A mod 4096 = A)%Z) by lia.
  assert (E2 : ((A + L + 4095) - (A + L + 4095) mod 4096 = A + L)%Z) by (Z.div_mod_to_equations; lia).
  rewrite E1, E2. rewrite !unsigned_lit by lia. split; [reflexivity|]. f_equal. lia.
Qed.

(* ================================================================= *)
(** ** __mprotect (ref        ; page-aligned arguments) *)
(* ================================================================= *)

Definition rmprotect_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (A L : Z) (errv : word) (lo : Z) (m : word -> option byte) (a : range_ans) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (munmap_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - 32, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4); (A, A + L)]%Z m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' (errno_addr tp) [C4 (rg_errno a errv)]
    /\ rw_cells psegs m' RPAGE_SIZE [C8 (Z_to_bv 64 4096)]
    /\ match a with
       | RgErr e => (1 <= e <= 4095)%Z
       | RgDone true => rw_cells psegs m' A [CB (Z.to_nat L) (repeat (Z_to_bv 8 0) (Z.to_nat L))]
       | RgDone false => True
       end.

Lemma rmprotect_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (A L P : Z) (errv : word) (lo : Z),
  stk psegs m lo (bv_unsigned sp) ->
  rw_cells psegs m (errno_addr tp) [C4 errv] ->
  rw_cells psegs m RPAGE_SIZE [C8 (Z_to_bv 64 4096)] ->
  mem_inv psegs m ->
  a0 = Z_to_bv 64 A -> a1 = Z_to_bv 64 L -> a2 = Z_to_bv 64 P ->
  (A mod 4096 = 0)%Z -> (L mod 4096 = 0)%Z -> (0 < A)%Z -> (0 < L)%Z -> (A + L + 4096 <= 2^64)%Z -> (0 <= P < 2^64)%Z ->
  (lo <= bv_unsigned sp - 32)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (A + L <= lo \/ bv_unsigned sp <= A)%Z ->
  (A + L <= errno_addr tp \/ errno_addr tp + 4 <= A)%Z ->
  (A + L <= AddrU.img_lo \/ AddrU.img_hi <= A)%Z ->
  (AddrU.img_hi <= lo)%Z -> (errno_addr tp + 4 <= RPAGE_SIZE \/ RPAGE_SIZE + 8 <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl psegs (at_node psegs) (enode (NMprotect A L P) (dec_mprotect A L))
       (epost (rmprotect_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc A L errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 rmprotect_entry) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros ST ERR PG MI -> -> -> AA LA A0 L0 AL PR LO SEP1 SEP2 SEP3 SEP4 SLO SEP5 TP.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4); (A, A + L)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold rmprotect_entry, RPAGE_SIZE in *. apply impl_enode.
  carve_frame 16%nat ST.
  step. step. step. step.
  do 7 step.
  destruct (rmprotect_args A L AA LA ltac:(lia) ltac:(lia) AL) as [E1 E2]. rewrite E2, E1.
  step. step_ecall.
  split. { at_node_solve. }
  intros rsp ans Hdec. pose proof (dec_mprotect_Some _ _ _ _ Hdec) as [ci D]. clear Hdec.
  rewrite (mmap_len_aligned L LA) in D.
  destruct ans as [e|[|]].
  - destruct D as [-> He]. sys_nret.
    step. call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_errno_ret in * by lia.
    step. step. step. step. release_frame FR ST (bv_unsigned sp).
    unfold rmprotect_post, munmap_ret, rg_errno. finish; lia.
  - rewrite D.
    assert (ROF : forall x : word, (A <= bv_unsigned x < A + L)%Z -> ro_addr psegs x = false) by (intros x Hx; apply ref_ro_addr_false; lia).
    sys_nret. lazymatch goal with H : mem_inv _ _ |- _ => rename H into MI end.
    step. call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_lit in * by lia.
    step. try rewrite sextw_small by lia. step. step. step. release_frame FR ST (bv_unsigned sp).
    unfold rmprotect_post, munmap_ret, rg_errno. finish.
  - rewrite D. sys_nret.
    step. call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_lit in * by lia.
    step. try rewrite sextw_small by lia. step. step. step. release_frame FR ST (bv_unsigned sp).
    unfold rmprotect_post, munmap_ret, rg_errno. finish; exact I.
Qed.

Lemma land_ones64 y : (0 <= y < 2^64)%Z -> Z.land y 18446744073709551615 = y.
Proof. intros. change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

(* ================================================================= *)
(** ** __mmap anonymous (ref        ; addr=0, flags=34, fd=-1, off=0) *)
(* ================================================================= *)

Definition rmmap_anon_post (isnone : bool) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (len : Z) (avoid : list (Z * Z)) (errv : word) (lo : Z) (m : word -> option byte) (a : mmap_ans)
    : machine_state -> Prop :=
  fun ms' =>
    match a with
    | MmErr e => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
        ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (ret_pc ra) fc None m' (seg_rom psegs)
        /\ munch [(bv_unsigned sp - 80, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m m'
        /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ stk psegs m' lo (bv_unsigned sp)
        /\ rw_cells psegs m' (errno_addr tp) [C4 (Z_to_bv 64 (mmap_fix_errno e))]
        /\ (1 <= e <= 4095)%Z
    | MmOk x => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m2,
        ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 x) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (ret_pc ra) fc None (mmap_raw isnone x len m2) (seg_rom psegs)
        /\ munch [(bv_unsigned sp - 80, bv_unsigned sp)]%Z m m2
        /\ wmono psegs m m2 /\ mem_inv psegs m2
        /\ stk psegs (mmap_raw isnone x len m2) lo (bv_unsigned sp)
        /\ rw_cells psegs m2 (errno_addr tp) [C4 errv]
        /\ mmap_addr_ok ATOP len avoid x = true
    end.

Lemma rmmap_anon_spec : forall (isnone : bool) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (len : Z) (avoid : list (Z * Z)) (errv : word) (lo : Z),
  let prot := (if isnone then 0 else 3)%Z in
  stk psegs m lo (bv_unsigned sp) ->
  rw_cells psegs m (errno_addr tp) [C4 errv] ->
  mem_inv psegs m ->
  a0 = Z_to_bv 64 0 -> a1 = Z_to_bv 64 len -> a2 = Z_to_bv 64 prot -> a3 = Z_to_bv 64 34 ->
  a4 = Z_to_bv 64 (-1) -> a5 = Z_to_bv 64 0 ->
  (0 < len <= 2^62)%Z ->
  (lo <= bv_unsigned sp - 80)%Z -> (ATOP <= lo)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl psegs (at_node psegs) (enode (NMmap 0 len prot 34) (if isnone then dec_mmap_none ATOP len avoid else dec_mmap ATOP len avoid))
       (epost (rmmap_anon_post isnone ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc len avoid errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 rmmap_entry) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros prot ST ERR MI -> -> -> -> -> -> LEN LO CEIL SEP1 TP.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp)]%Z m) as MU1.
  pose proof (wmono_refl psegs m) as WM.
  atop_facts.
  assert (PR : (0 <= prot < 4)%Z) by (destruct isnone; subst prot; lia). clearbody prot.
  unfold rmmap_entry. apply impl_enode.
  carve_frame 64%nat ST.
  do 8 step.
  step. step. if_cases K0; zify_cond K0. 2:{ exfalso. rewrite ?unsigned_lit in K0 by lia. lia. } clear K0.
  step. step. step. if_cases K1; zify_cond K1. 2:{ exfalso. rewrite ?unsigned_lit in K1 by lia. lia. } clear K1.
  step. step. if_cases K2; zify_cond K2. { exfalso. rewrite ?unsigned_lit in K2 by lia. lia. } clear K2.
  step. step.
  step. step. step_ecall.
  split. { at_node_solve. }
  intros rsp ans Hdec.
  assert (D : exists ci, match ans with
              | MmErr e => rsp = efferr_ci ci e /\ (1 <= e <= 4095)%Z
              | MmOk a => rsp = (if isnone then mkEffectU (Z_to_bv 64 a) [] [] [(wa a, Z_to_bv 64 (mmap_len len))] [] ci
                                 else mkEffectU (Z_to_bv 64 a) [] [(wa a, Z_to_bv 64 (mmap_len len))] [] [] ci)
                          /\ mmap_addr_ok ATOP len avoid a = true
              end).
  { destruct isnone; [pose proof (dec_mmap_none_Some _ _ _ _ _ Hdec) as [ci D] | pose proof (dec_mmap_Some _ _ _ _ _ Hdec) as [ci D]];
      exists ci; destruct ans; exact D. }
  clear Hdec. destruct D as [ci D]. destruct ans as [e|x].
  - clear MU1. destruct D as [-> He]. sys_nret.
    step. step. step.
    rewrite unsigned_errno_ret, zb_lxor_ones, Z.lor_0_l by lia.
    if_cases K; zify_cond K.
    + (* ret != -EPERM *)
      step. call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
      unfold sysret_val, sysret_errno in *. rewrite errno_of_errno_ret in * by lia.
      do 10 step. release_frame FR ST (bv_unsigned sp).
      unfold rmmap_anon_post, mmap_fix_errno. replace (e =? 1)%Z with false by (symmetry; apply Z.eqb_neq; lia).
      finish; lia.
    + (* ret == -EPERM -> -ENOMEM *)
      rewrite ?unsigned_lit in K by lia.
      step. step. step. step.
      replace (Z_to_bv 64 18446744073709551604) with (errno_ret 12) by (apply bv_eq; reflexivity).
      step. call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
      unfold sysret_val, sysret_errno in *. rewrite errno_of_errno_ret in * by lia.
      do 10 step. release_frame FR ST (bv_unsigned sp).
      unfold rmmap_anon_post, mmap_fix_errno. replace (e =? 1)%Z with true by (symmetry; apply Z.eqb_eq; lia).
      finish; lia.
  - clear MU. destruct D as [-> Hok]. pose proof (mmap_addr_ok_true _ _ _ _ Hok) as ((XA & X0 & XC) & XAV).
    pose proof (mmap_len_ge len) as ML.
    lazymatch goal with |- context [nret (MSsvc _ _ _ _ _ _ ?mc _) _] => rename mc into m2 end || idtac.
    destruct isnone; sys_nret_raw.
    all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
           set (m' := mm);
           assert (Hza : (0 <= x < 2^64)%Z) by lia; assert (Hzn : (0 <= mmap_len len < 2^64)%Z) by lia;
           assert (Hzan : (x + mmap_len len <= 2^64)%Z) by lia
         end.
    1: pose proof (rw_cells_unmaps_other psegs _ x (mmap_len len) Hza Hzn Hzan _ _ FR ltac:(cbn; lia)) as FR';
       pose proof (stk_unmaps_other psegs _ x (mmap_len len) Hza Hzn Hzan _ _ ST ltac:(lia)) as ST'.
    2: pose proof (rw_cells_zeros_other psegs _ x (mmap_len len) Hza Hzn Hzan _ _ FR ltac:(cbn; lia)) as FR';
       pose proof (stk_zeros psegs _ x (mmap_len len) Hza Hzn Hzan _ _ ST) as ST'.
    all: fold m' in FR', ST'; clear FR; rename ST into ST0.
    all: step; step; step.
    all: rewrite zb_lxor_ones, Z.lor_0_l by (rewrite ?unsigned_lit by lia; lia); rewrite ?unsigned_lit by lia.
    all: if_cases K; zify_cond K; rewrite ?land_ones64 in K by lia; [| exfalso; lia].
    (* jal __syscall_ret on a non-error value: lui a1,        ; addiw a1,a1,1 ; bltu a0,a1 (taken) ; ret *)
    all: step; step; step; step; if_cases K1; zify_cond K1; [| exfalso; rewrite ?unsigned_lit in K1 by lia; lia]; step.
    (*         ; epilogue *)
    all: do 9 step; release_frame FR' ST' (bv_unsigned sp); step.
    all: apply evt_done; unfold rmmap_anon_post, mmap_raw; cbv iota.
    all: do 14 eexists; eexists; split; [subst m'; reflexivity|].
    all: split; [exact MU1|]; split; [exact WM|]; split; [exact MI|]; split; [exact ST'|]; split; [exact ERR| exact Hok].
Qed.

(* ================================================================= *)
(** ** __mmap with MAP_FIXED (ref; flags = 50, A <> 0), decoder-generic *)
(* ================================================================= *)

Definition rmmap_fixed_post {X} (R : X -> word -> bool -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (A L : Z) (errv : word) (lo : Z) (m : word -> option byte) (a : X) : machine_state -> Prop :=
  fun ms' => exists (r : word) (u : bool) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    R a r u /\
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (sysret_val r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - 80, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4); (A, A + mmap_len L)]%Z m m'
    /\ (u = false -> wmono psegs m m')
    /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' (errno_addr tp) [C4 (sysret_errno r errv)].

Lemma rmmap_fixed_spec : forall {X} (dec : resp -> option X) (R : X -> word -> bool -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (A L P : Z) (errv : word) (lo : Z),
  (forall rsp a, dec rsp = Some a -> exists r u, R a r u /\ Nodes.strip rsp = fixed_shape A L r u) ->
  stk psegs m lo (bv_unsigned sp) ->
  rw_cells psegs m (errno_addr tp) [C4 errv] ->
  mem_inv psegs m ->
  a0 = Z_to_bv 64 A -> a1 = Z_to_bv 64 L -> a2 = Z_to_bv 64 P -> a3 = Z_to_bv 64 50 ->
  a4 = Z_to_bv 64 (-1) -> a5 = Z_to_bv 64 0 ->
  (0 < A)%Z -> (0 < L <= 2^62)%Z -> (A + mmap_len L < 2^64)%Z -> (0 <= P < 4)%Z ->
  (lo <= bv_unsigned sp - 80)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (A + mmap_len L <= lo \/ bv_unsigned sp <= A)%Z ->
  (A + mmap_len L <= errno_addr tp \/ errno_addr tp + 4 <= A)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl psegs (at_node psegs) (enode (NMmap A L P 50) dec)
       (epost (rmmap_fixed_post R ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc A L errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 rmmap_entry) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros DEC ST ERR MI -> -> -> -> -> -> A0 LEN AL PR LO SEP1 SEP2 SEP3 TP.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4); (A, A + mmap_len L)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (mmap_len_ge L) as ML.
  unfold rmmap_entry. apply impl_enode.
  carve_frame 64%nat ST.
  do 8 step.
  step. step. if_cases K0; zify_cond K0. 2:{ exfalso. rewrite ?unsigned_lit in K0 by lia. lia. } clear K0.
  step. step. step. if_cases K1; zify_cond K1. 2:{ exfalso. rewrite ?unsigned_lit in K1 by lia. lia. } clear K1.
  step. step. if_cases K2; zify_cond K2. 2:{ exfalso. rewrite ?unsigned_lit in K2 by lia. lia. } clear K2.
  (* MAP_FIXED detour: mv s0..s5 <- args ; jal __vm_wait (ret) ; mv back ; li t0,-1 *)
  set (z0 := Z_to_bv 64 0). set (zm1 := Z_to_bv 64 (-1)). set (z50 := Z_to_bv 64 50).
  set (zA := Z_to_bv 64 A). set (zL := Z_to_bv 64 L). set (zP := Z_to_bv 64 P).
  do 6 step. step. step. do 6 step. step.
  subst z0 zm1 z50 zA zL zP.
  step. step. step_ecall.
  split. { at_node_solve. }
  intros rsp ans Hdec. destruct (DEC rsp ans Hdec) as (r & u & HR & E). clear Hdec. rewrite <- Nodes.nret_strip, E. clear E.
  pose proof (bv_unsigned_in_range 64 r) as RR. change (bv_modulus 64) with (2^64)%Z in RR.
  destruct u; unfold fixed_shape; cbv iota.
  all: sys_nret.
  all: step; step; step.
  all: if_cases K; zify_cond K; [| exfalso; apply Z.lor_eq_0_iff in K; lia ].
  all: step; call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia |]; rename PC into ST; rename POST into ERR.
  all: do 10 step; release_frame FR ST (bv_unsigned sp).
  all: unfold rmmap_fixed_post; apply evt_done; exists r; eexists; do 15 eexists; split; [exact HR|]; split; [reflexivity|].
  all: split; [ eapply munch_weaken; [|exact MU]; intros y; cbn; lia |].
  all: split; [ first [intros; discriminate | intros _; assumption] |].
  all: split; [lazymatch goal with H : mem_inv psegs ?mm |- mem_inv psegs ?mm => exact H end|].
  all: split; [lazymatch goal with H : stk psegs ?mm ?a ?b |- stk psegs ?mm _ _ => exact H end|].
  all: lazymatch goal with H : rw_cells psegs ?mm ?a ?c |- rw_cells psegs ?mm _ _ => exact H end.
Qed.

(* ================================================================= *)
(** ** The inline brk ecalls of [alloc_meta] (       : brk(0);         /
           : brk(new)) as one-node [impl] facts, generic in the registers
    (cjson Ref/RF_am_H [ram_brk0_node]/[ram_brk_node_at], made image-level
    here so the malloc walks only relocate). *)
(* ================================================================= *)
Section BRKNODES.
Variables (x1 sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
          (m : word -> option byte).

Definition rbrk_regs (a0 : word) : _ :=
  mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 (Z_to_bv 64 214) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.

(** brk(0) at        : any value comes back, no memory effect *)
Lemma ram_brk0_node :
  impl psegs (at_node psegs) (enode (NBrk 0) dec_brk0)
       (epost (fun r ms' => ms' = MS (rbrk_regs (Z_to_bv 64 r)) F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x148))) fc None m (seg_rom psegs) /\ (0 <= r < 2^64)%Z))
       (MS (rbrk_regs (Z_to_bv 64 0)) F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x144))) fc None m (seg_rom psegs)).
Proof.
  unfold rbrk_regs. apply impl_enode. step_ecall. split. { at_node_solve. }
  intros rsp r Hdec. apply dec_brk0_Some in Hdec. destruct Hdec as (ci & -> & Hr). sys_nret.
  apply evt_done. split; [reflexivity| exact Hr].
Qed.

(** brk(req) at pc (        or        ): grown (result = req, the new pages zero-filled) or refused (result = cur) *)
Lemma ram_brk_node_at (pc : Z) :
  (pc = (addr! (AddrU.f___malloc_alloc_meta + 0x12c)) \/ pc = (addr! (AddrU.f___malloc_alloc_meta + 0x168)))%Z -> forall cur req, req <> 0%Z ->
  impl psegs (at_node psegs) (enode (NBrk req) (dec_brk cur req))
       (epost (fun a ms' => ms' = MS (rbrk_regs (Z_to_bv 64 (brk_res cur req a))) F (Z_to_bv 64 (pc + 4)) fc None (brk_mem m cur req a) (seg_rom psegs)))
       (MS (rbrk_regs (Z_to_bv 64 req)) F (Z_to_bv 64 pc) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_RF_mm_syscalls ()) [] "#$mNp%1p%2p%3p%4p'2g0000S10g000NS11g000hS12Q10f0g001BS13g001`S14Q!s%4g002ES15!s:-5!s/-5!sI&jS16O1O1S17O1S18O1!s$/S19O1S1:!s4';!s?,<O3Q!t[&Q13!t$1!s%%:!sr3=O3O2Q10Q!uK$3OQ!uC,3hO3O1Q11!s:&4Q!t/-4Q1=O3g004FS1>g005HS1?g006LS1@g007SS1AQ1@O1g008XS1Bg009_S1C!s8$:gS1DQ1?Q1Cg00;jS1Ef2!s@$<nS1Ff3f2O2O4g00>4S1GQ1C!sP%?7S1H!tR$H!ts$@>S1Ig00A?S1Jp,2x1p,2spp,2gpp,2t!s'$0p,2t1p,2t2p,2s0p,2s1g00B@S1Kg00BfS1L!wu5Q!wM'MO1S1N!s2%O!s,%Pg00CDS1Qf5f4f1O3O2p,2a1p,2a!s0$3p,2a4p,2a5p,2a6Q1KQ1P!w]'!x\&!s+-6!w`1O1O2S1Rp,2s!u&$3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$!u^$3p,2t4p,2t5p,2t6OOp,1F!tR%g00DRS1Sf7!t\$!uS$TO2!u7$fcg00DoS1Ug00EQS1VQ1PO1S1WO1S1Xg00F4S1Yp,1m!uo&4g00GBS1Z!xZ$O7O3i203ms'pB0120i211a!s1$1O2Q1IQ!wlR!u%%f2O2S1[!w$C!vMxf5!v8&Q1Xp,1mQ!ua,7f!{u'5!|&$g00HJS1\!|^$<!s+$>!{J$@Q!{r&Q1BQ1CO1Q!{c'Q1Ef4O1Q1Ff5f4O2O4Q!{T'Q!{O,!vW\Q1Qf7f6!z_I!v]xQ1Sf2Q!yw-Q1XQ!yX&!th%4!vp-3!yL%!yGe4O2S1]!yG~!yG>0O2S1^!yJ;i222pc!uX$2S1_g00HhS1`!y>3!y0$3!y0%4f3O2S1a!y'n6f5!y'~!y'9S1b!y-0!|2$!y/$S1c!y23!to%4S1d!y5;!y3]!vl$e!up~!up5f!up/<O2S1g!y79g00J0S1h!x{$Hg00K9S1i!y-%!#33%f0O3S1jg00KTS1k!y+$2g00LVS1l!#3e%F!~U'g00M8S1mQ1C!zW%nO3S1og00MZS1p!t5%!yih9f8f2!yi~!yi9q!vw%!yV4!t\%4S1r!yV5g00NZS1s!#?L$S1tO3pB1000pB1121i233rsp!s3$3O2i243ms1!sa$4Q!x8'<!x,7g00O\S1uQ1LQ1OO1S1vQ13!#>,,!#>9'!#>,1S1wg00P?Q1vQ1wO2O3S1xg00Q2S1yQ1lQ1VQ1vO1S1zO1S1{Q1mQ1zQ1xO2S1|O2S1}!x2${g00QLS1~!xF$gO2Q1|O3dQ1yg00RNS!ur$RnS!#6[$2Q!s6$SNQ1xO1Q21O3dS22g00TNS23!z3,3!uQ$TiS24g00UmS25Q1WQ!s+@g00VZQ1WO1S26!t~$W!w{%2Q26O4!s8+a5!s83t2O2!sp'!s`,s7!sN&!sP-gp!sP,!sV43!t841!s~63s11!t#+!sS-x1!t%3!s_0Q1RO2S27!t01s!t072s9!u05t0!u0>!v04a3!s~7t4!u/-O4S28Q1X!w[=!s_,a!wK4s0!u/88!u/6!w9?4!u/4!x98t3!u/-S29!sg,pO2S2:!u4As2!sd&S2;!wS'eO!xH80!sP+<!u9/1O2S2=!t-<!za54!u<8!wm'O4S2>!uC'?!~}%g!#5=$!#8/48S2@O3S2AQ!#7`&Q!#7[,!#=,%Q1nO3S2BQ!#7G6!tW&!x[/9Q!vS3!v8+!#7D&8f7!#7D$O2Q!v+$2=Q!u+,C!#6D9!s\%4S2D!#6D4Q1sQ24!t]Vf6!tT:E!vZCf2O2!#7R0!#7K$Q23!vg'WO1S2FQ27Q27O3S2G!s?$WQ1eQ1eO3Q1yQ!sE$O2Q1y!yR'O4Q1iQ!sR,l!s+$Wg00WG!s1$8Q2?O3f0g00X2i251xi261vn10112500021012600!t3$O2eS2HQ1iQ12Q2Fg00XWS2IQ2@O1!te&J!t9%g00Y]S2Kg00ZGS2L!sI%!#97%7O1S2M!#PA&7O1O1g00[FO3S2NO2!t9'!u1$!sv,[bS2OQ2@Q!sJ02Ae!z/&2Bg00\df7f6f2f1f0O5S2Pg00]oS2Qg00^IS2Rg00^iS2S!sz%_IO2O1S2TQ2TQ1Cp-0f2!t?$kf3g00_hS2U!xJ&7O2g00`fS2VQ!se$Q2RQ1V!uG$!#SI$2WO1!su%Xg00aFS2Yg00bMS2Zf8f7O2O1Q!sc+1WO2S2[O1S2\Q2Vg00cYS2]O1f0O6!#W4%!tS%dQS2^f0!tU&8O2S2_O2O3n0112100020100i272ci!{#$7O2S2`Q2QQ!uN/!sy'4Q2UQ2_Q2XQ2YQ2Zf9f8!ti%\!tl$!tQ34Q!tL-9O2!tI5!tC%S2a!~4n:f9f4!~4<b!~4:!s\%4S2c!~4i2_!tM8d!~,D4O2O3f0!wD,5!vl&6Q!yg+:O2!wK,;f:!wK?6!wK/;O2S2e!wN5S2f!#Sg$p-0f0!s`&8!t?,<O2S2g!tB,=!s8%h!tE12O6S2i!tH+8Q2^f2!sh&=O2S2jO2S2k!tK5l!xmn?f>!#7{=m!xm:!s\%4S2n!xmjj!tM8o!#;PDp!|8$3i284HdecpB1128f6!vr&7!}9$e!wP,<f;!xl31O6O3S2qQ1\Q1kQ2iQ1k!w#qg00eWS2r!w,<s!w,=Q2rO4S2t!w-:pf0O2S2u!s;&3Q2hQ1lQ2S!#eg$O2S2vO1S2w!s<$v!v5&:!zi,>O2S2x!v?%f0!v814!v8%y!v+jf@O2S2z!ux8{!ux4!t}%W!s/$WO1!#=H$S2|f2!uT+Q2|f0g00f_S2}p,1mg00gWS2~Q2[g00h7S30Q!#<u&hWS31f1O1Q1^O4Q2\O3S32O2S33i291pi2:2loi2;1nn200112900012112:12;p,1m!#=B-!sF%S34!#@dn?O2S35!v?736!{qCQ2UQ35Q2!vY'2RQ2[O1S37f1!vP,37f0Q32i2<2p0!u^&<!u^/Q2\!u]%9!u]'<00!y'/5O6S38!#A{%128f0!t<$!t/'!yw%<!}-$z!}-&1mQ2vf0!}/36!yu$39!yukB!|l93:!yr3!yV/2Q33!x^7S3;!xHoAO2S3<!tm8=!xHH<!vj$!x5-1Q32!x/:!w$+7O6S3>!wr0!wl/?!~e,C!#;i'!ws$Q3!sP&f1f0O4!x$39!x$%?Q1\!w}$Ig00iUS3@Q2M!us$N!s}&DO2S3A!vOQ3A!vE8BO5S3Cp,1Fg00jES3DQ1P!vU$!#6h$TO2S3EO3S3F!ve'g00jjS3GQ2}g00kc!vu$2\O2S3HQ2~Q2[Q!#3#&Q31f2O!#`l&1O2S3I!#3+'J!v;$O2S3K!y&,!uo$!zwiF!zw:L!zw4}!u9%!u144O1Q1e!u#+MO2S3N!z~5S3Of0O3i2=1m!s8$=!x0$WQ1c!s+$2!tb+!#xK0;!#sX,3P!si%>1b!si$>!#Ls&cO2Q3Fg00l\S3Q!#ep'6S3R!t$&3PQ1WeQ3FQ1WeO3S3Sg00mfS3T!sD+!vqkG!vq:U!vqL5O1Q1]!vq&O2S3V!vn7WQ1IQ!wo%f0!s{+!z1$Q3HQ3M!yQ&!sb,S3X!se&>Q1\Q2|!tQ=3O1Q1[O4S3Y!xG&ZO2S3[Q2|!vF&!tN/Q3P!tO'f0!tz/i2?1o!t@$?g00nBS3\!sb$O!vzZE!vz:]!tT2Q3[!|=/y!#31$Q!sN&!wJ-!sN/S3^O2O4!va-Z!}4+_g00oG!vK$3YO2S3`O6Q3Ff0O6i2@1HpB212@!#7K%3B!#6VGAQ2XQ3J!#54-:O6S3aO2S3bg010VS3c!stD!so/f:O=O6!{053^!#9>'3bO3e!s2$8!s+$;!s+$:f1f0O2i2A1z!#:2'1!#8%$A12A!sK$9f0O!$&-$kf9Q2UQ2j!#7`&UQ2vO1!#7Q03!#7Q$d!#7Q'Q!#7L-2x!xoQ2x!xh8eO5S3!#iL$!#6|+!x1,2\!x1+g!#6?E!#D:2!w|0!}2-hf0!s3&=Q3RQ3SQ!#3OB!#<Z&!t%Di!tW,!~5/!u4-S3j!}}1!}z%!}O+!sh-!}O<!}J%Q!}E&h!tp$6!sX2!tp1!|T-6!uA@S3k!|U%gg011`S3lp,1mO1!|?+!|:1e!|:G!#JE%\!#JA1S3mO2S3nQ3c!soD!sj/f4!|5:k!wN,oQ3n!|8+!#En$?01!#HM&1f1O1!u?$?!#Nom>f=Q!#Nj<3p!#4l2!#Nj%!s]&4S3q!yh5!#RrWg!tN8r!wqCS3sQ2iO2O3ef8!xY%0128!#39%7Q2^f1!t'$O3S3t!#RT&k!#RTu12nS3u!vh<v!vh:?f>Q3uO4S3w!vh6!#RJ,!#5%8jQ3rO5S3x!#4>3!#4'73o!#3ME!}S/!~o<y!~o@!~=9!~o?o!sX$e!~oKe!~oBz!~o&Q!~j>3s!#9H,\!#]C23{O2S3|!~G$!zEB!sj/f2!~G:z!#;V+|O3e!}zr!z8>}!}z>!z8%~!}z93sQ2k!|i4n0112>01020101f0O!#~$$!#=q$7!#=k$n2011000!#=f&5000!w>$8!sR-!s^%3O4O=O9f6!t0+@!#>2'0f5Q1=O!{b%0Q1=Q1_Q!$1q>!$1h6!$/j2=!$/j&4!{A,!$/[A!$,c/=O2S41!z_;!$,^%Q1iQ1j!#ta&o!x[8!$&i%!tU/!$&Z5Q!$&L2!$&E&!sE$!$&>+=!zW81xQ!$$x&Q!$$s$41!$$s'22Q!$$C1Q24Q!#w8%41!#6r<42O3S43!#p/'!{29C!uU3!#uk>E!tCC!#ty<!#s?+Q2IQ42!#s:&44!t]$WQ2KQ2L!s?&!#rf1!sJ,OQ42!sE143!#ra+Q2PQ!#ob+!#nP9b!ug4!#mF=d!ugD!#l[,!#kH$!#j%:m!tF4!#hw=o!xLE5!#h4$!#h+'!#gTFs!tR4!#fC945f0O2S46!#:w'2hQ!#f0'!#eU:{!t,3!#bi=!#9m%!uY>Q!#`a=!#`09!#_>%!tP/!#^q<!#HH%!tP@!#]?6!#\R,Q!#[D$Q!#[?$41Q3EO3S47!tM,!#Z<E!#S1%!u'/!#Xv648!#>S,!#Xq$4!#TG$!#Xq7!s%/5Q19O!$M_449!sx+!#Y$&40O2Q47Q3Q!#7%'6S4:!t2&49Q1WeQ47!#X{%4;!#?~%!s?$!uS9U!uS4!#W[64<Q!#W&3!#VS-4<!vH/9!ss'!#@9=48Q!#U/+!sX,!#UW@!tu/!#UW-4=!#@7$_Q3`O6Q47!#Ku4B!ycEaO2S4>Q!#Ti+!sT<!#TiF4=!{6+4>!#Ti=!#TdA!#T5/!#:D$!z~/!#R{L!vZ,!#<\0!xR,?!{#-4:Q!yTG=!t%J@Q!#RZ@4@!tx/!yVH?Q!#GC+!sX,p!#Fi:6!tx@S4A!#Fi5!y^7e!y^EmO2S4B!#R:,!y^=!#R:E4A!ve,CQ4B!#R:\!#Q>%!|S/!#Q-<!#H|%!#;%?D!#PC7!#P/E!#O-%!tX/!#Nv6!#:},!{j,x!{jI4C!{4F4?Q!#NA@!y|:!zV?CQ!#Mp+!zVFe!zVBE!zVF4DQ3{O2S4F!#M~,!z3>!#M~D4E!wK,F!#M~:!#M&%!x4/!#Lr94D!#Lr~!#Lr@n200!sh&2!sq$!s'$!$]zH1!$@n$2f1!$]z=g0146S4G!#PY+4f3!$WM$O1!v@$!#MM&f6!$\A9!sW%!$\AA4GQ3I!sx']!#6p97ei2B2NZ!s_$Bi2C3req!s3$Ci2D3cur!s3$Di2E3H!$Zo%E!s+$2o").
Qed.
End BRKNODES.
End CANSEC1.
