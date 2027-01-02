(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]


























 *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrP.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac ITree Nodes SysStep Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import MM_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_RF_mm_syscalls () := KReplay.lz_vm "##Z,I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic2or!s@;eq00K!sx?2!sD=8positive!sKI1!sKG3C!tu73not!tt@1C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib5ITree4implI!si[Nodes4node00C:!skU4D17b2DP5DPImg5psegsC!t[`7at_nodeI:!v4_3Exc3exc00!v9[6Decode7brk_ans00!wma5enodeK!wnf8C!uHbdec_brk!uFcpostI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state!vy]6MState2MS!uC\Frame3mkRC45stdpp9bitvector;definitions7Z_to_bv!~$>N02!tTW6Common;MM_syscalls!z2$resC56Stdlib6ZArith6BinInt1Z3addK!#3s09Datatypes6option02I!uH@2bv!w?Y!u#;mem!wL[8PropExec7seg_rom!#6H78eq_ind_r!zxa:impl_!}E$!so[7SysStep9evt_ecall!#:@73and!#3>b4respI!xZC0!x|D!#9\[4Exec3evt!u>bnretK!zPD1!}=AD!}=&_obligation_1K!#>\:1C!#4MX:fetch_word!w@<4bool!w>>!sF%!tP[8is!yn%K!yn<1!#63a5MSsvcK!tn:5!t^$7Prelude4tree02!sSO!up<!sS3get!sQA3Sem2w0!vhZ>ms_svc_pending!t9E7reg_!tc>!t>B7ms_regs!x#84True!#Cw]!#>D$areg!#>Ba<!#>B%_Some!#H+9x!#HF3!{D-list!sF?prod!sF>3nat00K!w%J5!zo$=S!#9d$Effect01K!tkA1!vAb8zeros_of!snb=brk_new_pagesI!uiP7MemCopy!#AX]!#Cz%eff0_ciK!smb!#G3&!#5-K3Run;apply_!vn$!w{B2K!yhA!xC\3Mem2wa!#4CH9bvmap_set!#:+@6bv_add!v&O<!v&%writes!s_Vunmaps!#8Ia;lit_add_lit!#BH76!#BH$!#>q_8evt_don!#BCc?!up%mem!yY%!svc:nret_MSsvc!sqc>!ti,none!|lk2C<!soU!#T8&>RF_mm!#Hi+CANSEC18BRKNODES9r!#J|$gs".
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
  (A + L <= AddrP.img_lo \/ AddrP.img_hi <= A)%Z ->
  (AddrP.img_hi <= lo)%Z -> (errno_addr tp + 4 <= RPAGE_SIZE \/ RPAGE_SIZE + 8 <= errno_addr tp)%Z ->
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
       (epost (fun r ms' => ms' = MS (rbrk_regs (Z_to_bv 64 r)) F (Z_to_bv 64 (addr! (AddrP.f___malloc_alloc_meta + 0x148))) fc None m (seg_rom psegs) /\ (0 <= r < 2^64)%Z))
       (MS (rbrk_regs (Z_to_bv 64 0)) F (Z_to_bv 64 (addr! (AddrP.f___malloc_alloc_meta + 0x144))) fc None m (seg_rom psegs)).
Proof.
  unfold rbrk_regs. apply impl_enode. step_ecall. split. { at_node_solve. }
  intros rsp r Hdec. apply dec_brk0_Some in Hdec. destruct Hdec as (ci & -> & Hr). sys_nret.
  apply evt_done. split; [reflexivity| exact Hr].
Qed.

(** brk(req) at pc (        or        ): grown (result = req, the new pages zero-filled) or refused (result = cur) *)
Lemma ram_brk_node_at (pc : Z) :
  (pc = (addr! (AddrP.f___malloc_alloc_meta + 0x12c)) \/ pc = (addr! (AddrP.f___malloc_alloc_meta + 0x168)))%Z -> forall cur req, req <> 0%Z ->
  impl psegs (at_node psegs) (enode (NBrk req) (dec_brk cur req))
       (epost (fun a ms' => ms' = MS (rbrk_regs (Z_to_bv 64 (brk_res cur req a))) F (Z_to_bv 64 (pc + 4)) fc None (brk_mem m cur req a) (seg_rom psegs)))
       (MS (rbrk_regs (Z_to_bv 64 req)) F (Z_to_bv 64 pc) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_RF_mm_syscalls ()) [] "#$mNp%1p%2p%3p%4p'2g0000S10g000NS11g000hS12Q10f0g001BS13g001`S14Q14g002ES15Q!s%&4!s%:5!s++g002jS16O1O1S17O1S18O1!s$/S19O1S1:!s<3;O3Q!tX&Q13!t'1!t-+9!sV,<!s1,=O3O2Q10Q!uP$3OQ!uH,3hO3O1Q11!s:&4Q!t7-4Q1=O3g004FS1>g005IS1?g006NS1@g007VS1AQ1@O1g008\S1Bg009dS1C!s8$:mS1DQ1?Q1Cg00<1S1Ef2!s@$=6S1Ff3f2O2O4g00>=S1GQ1C!sP%?AS1H!tR$H!ts$@HS1Ig00AJS1Jp,2x1p,2spp,2gpp,2t!s'$0p,2t1p,2t2p,2s0p,2s1g00BLS1Kg00C2S1L!wc7!wR&MO1S1N!s2%O!s,%Pg00CPS1Qf5f4f1O3O2p,2a1p,2a!s0$3p,2a4p,2a5p,2a6Q1KQ1P!we'!w_/!s+%6!xC1O1O2S1Rp,2s!u&$3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$!u^$3p,2t4p,2t5p,2t6OOp,1F!tR%g00D_S1Sf7!t\$!uS$TO2!u7$fcg00E<S1Ug00E^S1VQ1PO1S1WO1S1Xg00FAS1Yp,1m!uo&4g00GPS1Z!xZ$O7O3i203ms'pB0120i211a!s1$1O2Q1IQ!wlR!u%%f2O2S1[!w$C!vMxf5!v8&Q1Xp,1mQ!ua,7f!{u'5!|&$g00HYS1\!|^$;!s+$>!{J$@Q!{r&Q1BQ1CO1Q!{c'Q1Ef4O1Q1Ff5f4O2O4Q!{T'Q!{O,!vW\Q1Qf7f6!z_I!v]xQ1Sf2Q!yw-Q1XQ!yX&!th%4!vp-3!yL%!yGe4O2S1]!yG~!yG>0O2S1^!yJ;i222pc!uX$2S1_g00I7S1`!y>3!y0$3!y0%4f3O2S1a!y'n6f5!y'~!y'9S1b!y-0!|2$!y/$S1c!y23!to%4S1d!y5;!y3]!vl$e!up~!up5f!up/;O2S1g!y79g00J@S1h!x{$Hg00KJS1i!y-%!#33%f0O3S1jg00KeS1k!y+$2g00LhS1l!#3e%F!~U'g00MJS1mQ1C!zW%nO3S1og00MlS1p!t5%!yih9f8f2!yi~!yi9q!vw%!yV4!t\%4S1r!yV5g00NmS1s!#?L$S1tO3pB1000pB1121i233rsp!s3$3O2i243ms1!sa$4Q!x8';!x,7g00P0S1uQ1LQ1OO1S1vQ13!#D105!#>,6S1wg00PSQ1vQ1wO2O3S1xg00QFS1yQ1lQ1VQ1vO1S1zO1S1{Q1mQ1zQ1xO2S1|O2S1}!x2${g00Q`S1~!xF$gO2Q1|O3dQ1yg00RbS!ur$SBS!#6[$2Q!s6%bQ1xO1Q21O3dS22g00TbS23!z3,3!uQ$U=S24g00VBS25Q1WQ!s+@g00VoQ1WO1S26!t~$W!w{%2Q26O4!s8+a5!s83t2O2!sp'!s`,s7!sN&!sP-gp!sP,!sV43!t841!s~63s11!t#+!sS-x1!t%3!s_0Q1RO2S27!t01s!t072s9!u05t0!u0>!v04a3!s~7t4!u/-O4S28Q1X!w[=!s_,a!wK4s0!u/88!u/6!w9?4!u/4!x98t3!u/-S29!sg,pO2S2:!u4As2!sd&S2;!wS'eO!xH80!sP+<!u9/1O2S2=!t-<!za54!u<8!wm'O4S2>!uC'?!~}%g!#5=$!#8/48S2@O3S2AQ!#7`&Q!#7[,!#=,%Q1nO3S2BQ!#7G6!tW&!x[/9Q!vS3!v8+!#7D&8f7!#7D$O2Q!v+$2=Q!u+,C!#6D9!s\%4S2D!#6D4Q1sQ24!t]Vf6!tT:E!vZCf2O2!#7R0!#7K$Q23!vg'WO1S2FQ27Q27O3S2G!s?$WQ1eQ1eO3Q1yQ!sE$O2Q1y!yR'O4Q1iQ!sR,l!s+$Wg00W\!s1$5Q17O1Q2?O3f0g00XGi251xi261vn10112500021012600!t8$O2eS2HQ1iQ12Q2Fg00XlS2IQ2@O1!tj&J!t>%g00Z2S2Kg00Z\S2L!sI%!#9<%7O1S2MQ13Q18O1g00[[O3S2NO2!t4'!u1$!sq,\7S2OQ2@Q!sJ02Ae!z/&2Bg00]:f7f6f2f1f0O5S2Pg00^FS2Qg00^`S2Rg00_@S2S!sz%_`O2O1S2TQ2TQ1Cp-0f2!t?$kf3g00`?S2U!xJ&7O2g00a=S2VQ!se$Q2RQ1V!uB$!#SI$2WO1!su%Xg00a]S2Yg00beS2Zf8f7O2O1Q!sc+1WO2S2[O1S2\Q2Vg00d2S2]O1f0O6!#W4%!tS%djS2^f0!tU&8O2S2_O2O3n0112100020100i272ci!{#$7O2S2`Q2QQ!uN/!sy'4Q2UQ2_Q2XQ2YQ2Zf9f8!ti%\!tl$!tQ34Q!tL-9O2!tI5!tC%S2a!~4n:f9f4!~4<b!~4:!s\%4S2c!~4i2_!tM8d!~,D4O2O3f0!wD,5!vl&6Q!yg+:O2!wK,;f:!wK?6!wK/;O2S2e!wN5S2f!#Sg$p-0f0!s`&8!t?,<O2S2g!tB,=!s8%h!tE12O6S2i!tH+8Q2^f2!sh&=O2S2jO2S2k!tK5l!xmn?f>!#7{=m!xm:!s\%4S2n!xmjj!tM8o!#;PDp!|8$3i284HdecpB1128f6!vr&7!}9$e!wP,<f;!xl31O6O3S2qQ1\Q1kQ2iQ1k!w#qg00f1S2r!w,<s!w,=Q2rO4S2t!w-:pf0O2S2u!s;&3Q2hQ1lQ2S!#eg$O2S2vO1S2w!s<$v!v5&:!zi,>O2S2x!v?%f0!v814!v8%y!v+jf@O2S2z!ux8{!ux4!t}%W!s/$WO1!#=H$S2|f2!uT+Q2|f0g00g:S2}p,1mg00h2S2~Q2[g00hRS30Q!#<u&i2S31f1O1Q1^O4Q2\O3S32O2S33i291pi2:2loi2;1nn200112900012112:12;p,1m!#==-!sF%S34!#@dn?O2S35!v?736!{qCQ2UQ35Q2!vY'2RQ2[O1S37f1!vP,37f0Q32i2<2p0!u^&<!u^/Q2\!u]%9!u]'<00!y'/5O6S38!#A{%128f0!t<$!t/'!yw%<!}-$z!}-&1mQ2vf0!}/36!yu$39!yukB!|l93:!yr3!yV/2Q33!x^7S3;!xHoAO2S3<!tm8=!xHH<!vj$!x5-1Q32!x/:!w$+7O6S3>!wr0!wl/?!~e,C!#;i'!ws$Q3!sP&f1f0O4!x$39!x$%?Q1\!w}$Ig00j1S3@Q2M!us$N!s}&DO2S3A!vOQ3A!vE8BO5S3Cp,1Fg00jaS3DQ1P!vU$!#6h$TO2S3EO3S3F!ve'g00kFS3GQ2}g00l?!vu$2\O2S3HQ2~Q2[Q!#3#&Q31f2O!#`l&1O2S3I!#3+'J!v;$O2S3K!y&,!uo$!zwiF!zw:L!zw4}!u9%!u144O1Q1e!u#+MO2S3N!z~5S3Of0O3i2=1m!s8$=!x0$WQ1c!s+$2!tb+!#xS0!#\e':!#sg33P!sx%>1b!sx$>!#M&&cO2Q3Fg00m8S3Q!#f#'6S3R!t7&3PQ1WeQ3FQ1WeO3S3Sg00nCS3T!sD+!w$kG!w$:U!w$L5O1Q1]!w$&O2S3V!v}7WQ1IQ!w~%f0!s{+!z@$Q3HQ3M!y`&!sb,S3X!se&>Q1\Q2|!tQ=3O1Q1[O4S3Y!xV&ZO2S3[Q2|!vF&!tN/Q3P!tO'f0!tz/i2?1o!t@$?g00n_S3\!sb$O!vzZE!vz:]!tT2Q3[!|L/y!#3@$Q!sN&!wJ-!sN/S3^O2O4!va-Z!}C+_g00oe!vK$3YO2S3`O6Q3Ff0O6i2@1HpB212@!#7Z%3B!#6eGAQ2XQ3J!#5C-:O6S3aO2S3bg0115S3c!stD!so/f:O=O6!{053^!#9M'3bO3e!s2$8!s+$;!s+$:f1f0O2i2A1z!#:A'1!#88$A12A!sK$9f0O!$&=$kf9Q2UQ2j!#7o&UQ2vO1!#7`03!#7`$d!#7`'Q!#7[-2x!xoQ2x!xh8eO5S3!#i[$!#73+!x1,2\!x1+g!#6NE!#DI2!w|0!}2-hf0!s3&=Q3RQ3SQ!#3OB!#<i&!t%Di!tW,!~5/!u4-S3j!}}1!}z%!}O+!sh-!}O<!}J%Q!}E&h!tp$6!sX2!tp1!|T-6!uA@S3k!|U%gg012@S3lp,1mO1!|?+!|:1e!|:G!#JT%\!#JP1S3mO2S3nQ3c!soD!sj/f4!|5:k!wN,oQ3n!|8+!#E}$?01!#H\&1f1O1!u?$?!#N~m>f=Q!#Ny<3p!#4l2!#Ny%!s]&4S3q!yh5!#S%Wg!tN8r!wqCS3sQ2iO2O3ef8!xY%0128!#39%7Q2^f1!t'$O3S3t!#Rc&k!#Rcu13OS3u!vh<v!vh:?f>Q3uO4S3w!vh6!#RY,!#5%8jQ3rO5S3x!#4>3!#4'73o!#3ME!}S/!~o<y!~o@!~=9!~o?o!sX$e!~oKe!~oBz!~o&Q!~j>3s!#9H,\!#]R23{O2S3|!~G$!zEB!sj/f2!~G:z!#;V+|O3e!}zr!z8>}!}z>!z8%~!}z93sQ2k!|i4n0112>01020101f0O!#~7$!#=q$7!#=k$n2011000!#=f&5000!w>$8!sR-!s^%3O4O=O9f6!t0+@!#>2'0f5Q1=O!{b%0Q1=Q1_Q!$2$>!$1w6!$/y2=!$/y&4!{A,!$/jA!$,r/=O2S41!z_;!$,m%Q1iQ1j!#tp&o!x[8!$&x%!tU/!$&i5Q!$&[2!$&T&!sE$!$&M+=!zW81xQ!$%/&Q!$%&$41!$%&'22Q!$$R1Q24Q!#wG%41!#6r<42O3S43!#p>'!{29C!uU3!#uz>E!tCC!#u0<!#sI+Q2IQ42!#sD&44!t]$WQ2KQ2L!s?&!#ru1!sJ,OQ42!sE143!#rp+Q2PQ!#oq+!#n_9b!ug4!#mU=d!ugD!#lj,!#kW$!#j8:m!tF4!#i-=o!xLE5!#hC$!#h;'!#gcFs!tR4!#fR945f0O2S46!#:w'2hQ!#f?'!#ed:{!t,3!#bx=!#9m%!uY>Q!#`p=!#`?9!#_M%!tP/!#_$<!#HH%!tP@!#]N6!#\a,Q!#[S$Q!#[N$41Q3EO3S47!tM,!#ZKE!#S1%!u'/!#Y,648!#>S,!#Y$$4!#TG$!#Y$75Q!$R>+O2S49!sd+!#Xl&40O2Q47Q3Q!#6m'6S4:!sv&49Q1WeQ47!#Xg%4;!#?j%!s?$!u?9U!u?4!#WG64<Q!#Vn3!#V?-4<!v4/9!ss'!#?}=48Q!#Ts+!sX,!#UC@!tu/!#UC-4=!#?{$_Q3`O6Q47!#Ka4B!yOEaO2S4>Q!#TU+!sT<!#TUF4=!zz+4>!#TU=!#TPA!#Sy/!#:0$!zj/!#RgL!vZ,!#<H0!xR,?!zk-4:Q!yTG=!t%J@Q!#RF@4@!tx/!yVH?Q!#G/+!sX,p!#FU:6!tx@S4A!#FU5!y^7e!y^EmO2S4B!#Q~,!y^=!#Q~E4A!ve,CQ4B!#Q~\!#Q&%!|S/!#Pr<!#Hh%!#:m?D!#P/7!#OsE!#Nr%!tX/!#Nb6!#:i,!{j,x!{jI4C!{4F4?Q!#N,@!y|:!zV?CQ!#M\+!zVFe!zVBE!zVF4DQ3{O2S4F!#Mj,!z3>!#MjD4E!wK,F!#Mj:!#Ln%!x4/!#L^94D!#L^~!#L^@n200!sh&2!sq$!s'$!$]uH1!$@i$2f1!$]u=g014XS4G!#PE+4f3!$WH$O1!v@$!#M9&f6!$\<9!sW%!$\<A4GQ3I!sx']!#6p97ei2B2NZ!s_$Bi2C3req!s3$Ci2D3cur!s3$Di2E3H!$Zj%E!s+$2o").
Qed.
End BRKNODES.
End CANSEC1.
