                                  
                                                                                                                                                                                                                                                                                 
                                                                                                                    
                                                                                             
                                                                                                            
                                                                                                                    
                                                                                                                   
                                                                                                                   
                                                                                     
                                                                                                                    
                                                                                                                     
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Tgt_checksum_fuzzer_dsl_asan_ubsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import PropExec AgentLib AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlanAsan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupHSAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlan2Asan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupHS2Asan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanRelayout.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Module AHS.

Definition SEGS := Tgt_checksum_fuzzer_dsl_asan_ubsan.M.loaded_segments.
Definition LIM : Z := source_alloc_limit.

Section X.
  Variable nx0 : nat.
  Let A := BOTH. Let LIMIT := LIM.
  Definition c_wjoin (cs : acs) (b : expr) (n : Z) : option acs :=
    let '(bb, bo) := split_lit b in
    let k := kn cs in
    if (fresh_ok nx0 cs && expr_vars_lt (nxt cs) bb && Z.leb 1 n && Z.leb n 8
        && kn_readable SEGS k k bb bo (Z.to_nat n))%bool
    then Some (set_kn (bump cs 1) (KWord (SA bb bo) (Z.to_nat n) (EVar (nxt cs)) :: kn_cutout k bb bo (ELit n)))
    else None.
  Definition c_bandhi (cs : acs) (v : nat) : option acs :=
    let k := kn cs in
    let b := escale 4096 (EVar v) in
    match find_disj k b (ELit MID_LO) with
    | Some (c1, o1, n1, c2, o2, ELit L) =>
        match xlo k n1, xlo k (EVar v), xhi k (EVar v) with
        | Some nlo, Some lov, Some hiv =>
            if (expr_eqb c1 b && Z.eqb o1 0 && expr_eqb c2 (ELit MID_LO) && Z.eqb o2 0
                && Z.ltb 0 L && Z.ltb L two64 && Z.leb 1 nlo && Z.leb 0 lov && Z.leb hiv (2 ^ 52 - 1)
                && Z.ltb MID_LO (4096 * lov + nlo))%bool
            then Some (add_kn cs [KRange (EVar v) ((MID_LO + L + 4095) / 4096) hiv])
            else None
        | _, _, _ => None
        end
    | _ => None
    end.
  Definition c_vis (cs : acs) (b n : expr) : option acs := vis_add A LIMIT cs b n (kimg_clip A (kn cs)).
  Definition c_brkvar (cs : acs) : option acs :=
    let k := kn cs in let b := a_brk cs in
    match xlo k b, xhi k b with
    | Some lo, Some hi =>
        if (fresh_ok nx0 cs && page_aligned k b && Z.leb 0 lo && Z.ltb hi two64)%bool then
          let v := nxt cs in let nb := escale 4096 (EVar v) in
          let ss := a_ss cs in
          Some (ACS (mk_ss (s_pc ss) (s_regs ss) (KRange (EVar v) ((lo + 4095) / 4096) (hi / 4096) :: KRange (esub nb b) 0 0 :: s_know ss) (S v))
                    (a_maps cs) (a_totsz cs) (a_ylo cs) (a_eager cs) (a_vis cs) (a_ghost cs) (a_abytes cs) nb (a_fd cs) (a_tidset cs))
        else None
    | _, _ => None
    end.
  Definition XNSc (id : nat) (args : list expr) (cs : acs) : option acs :=
    match id, args with
    | 1%nat, [b; ELit n] => c_wjoin cs b n
    | 2%nat, [EVar v] => c_bandhi cs v
    | 3%nat, [b; n] => c_vis cs b n
    | 4%nat, [] => c_brkvar cs
    | _, _ => None
    end.
End X.

Definition XE (id : nat) (args : list expr) (cs : acs) : option (Z * list spiece * acs) := None.
Definition XB (id : nat) (args : list expr) (cs : acs) : option (acs * acs) := None.

                                                                                            
                                                                                                          
Definition EXTRA : list (Z * nat) :=
  [((addr! (AddrAU.f___malloc_alloc_meta)), 182%nat); ((addr! (AddrAU.f_dl_iterate_phdr)), 106%nat); ((addr! (AddrAU.f____interceptor_memcpy)), 380%nat); ((addr! (AddrAU.f___init_libc)), 139%nat); ((addr! (AddrAU.f___init_tls)), 175%nat)].
Definition IT0n : itab := mk_itab_ranges SEGS (startup_plan_ranges_0 ++ EXTRA).
Definition ITBn : itab := mk_itab_ranges SEGS (startup_plan_ranges_A ++ EXTRA).
Definition ITCn : itab := mk_itab_ranges SEGS (startup_plan_ranges_B ++ EXTRA).
Definition ITDn : itab := mk_itab_ranges SEGS (startup_plan_ranges_C ++ EXTRA).
Definition IT2n : itab := mk_itab_ranges SEGS (startup2_plan_ranges ++ EXTRA).

                          
Fixpoint hs_get (m : list (nat * acs)) (h : nat) : option acs :=
  match m with [] => None | (h', c) :: r => if Nat.eqb h h' then Some c else hs_get r h end.

                                                                                                               
                                                       
Definition foot_eqb (K K' : kentry) : bool :=
  match K, K' with
  | KWord a w _, KWord a' w' _ => saddr_eqb a a' && Nat.eqb w w'
  | KRange e _ _, KRange e' _ _ => expr_eqb e e'
  | KZero a _, KZero a' _ | KWr a _, KWr a' _ | KUnk a _, KUnk a' _ => saddr_eqb a a'
  | KFill a _ c, KFill a' _ c' => saddr_eqb a a' && Z.eqb c c'
  | KBlob a _ k, KBlob a' _ k' => saddr_eqb a a' && Nat.eqb k k'
  | _, _ => kentry_eqb K K'
  end%bool.

Fixpoint find_foot (k : list kentry) (K' : kentry) : option kentry :=
  match k with
  | [] => None
  | K :: r => if kentry_eqb K K' then Some K else match find_foot r K' with Some x => Some x | None => if foot_eqb K K' then Some K else None end
  end.

Fixpoint pick (k : list kentry) (ks : list kentry) : list kentry :=
  match ks with
  | [] => []
  | K' :: r => match find_foot k K' with Some K => K :: pick k r | None => pick k r end
  end.

                                                                                                                 
                                                                                        
Definition weaken (cs ch : acs) : acs :=
  let ss := a_ss cs in
  with_ss cs (mk_ss (s_pc ss) (s_regs ss) (pick (kn cs) (kn ch)) (s_next ss)).

Fixpoint hs_upd (m : list (nat * acs)) (h : nat) (cs : acs) : list (nat * acs) :=
  match m with
  | [] => []
  | (h', c) :: r => if Nat.eqb h h' then (h', weaken cs c) :: r else (h', c) :: hs_upd r h cs
  end.

Fixpoint settle (fuel : nat) (run : (nat -> option acs) -> cres) (m : list (nat * acs)) : list (nat * acs) * cres :=
  match fuel with
  | O => (m, run (hs_get m))
  | S f =>
      match run (hs_get m) with
      | CErr 3 (PHandoff h) cs => settle f run (hs_upd m h cs)
      | res => (m, res)
      end
  end.

Definition chk (IT : itab) (nx : nat) (HS : nat -> option acs) (start : acs) (p : plan) : cres :=
  check SEGS IT BOTH nx LIM (XNSc nx) XE XB HS 0 400048 3000 None start p.

Definition RL (r : bool) (cs : acs) : acs := ARL.relayout r BOTH cs.
Definition get0 (m : list (nat * acs)) (h : nat) : acs := match hs_get m h with Some c => c | None => both_init false end.

End AHS.
