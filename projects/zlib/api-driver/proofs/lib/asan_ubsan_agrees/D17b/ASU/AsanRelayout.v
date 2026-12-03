                                  
                                                                                                                                                                                                                                                                               
                                                                                                               
                                                                                                                   
                                                                                                                    
                                                                                                            
                                                                                                                    
                                                                              
                                                                                                                    
                         
                                                                                                                 
                                                                         
                                                                      
                                                          
                                                                                                         
                                                                                
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Module ARL.

Definition old_str0 : expr := eaddz e_auxv 160.
Definition old_str1 : expr := eadd old_str0 (eaddz (EVar V_L0) 1).
Definition old_atr : expr := eadd (eaddz e_auxv 160) (escale 8 (EVar V_W)).
Definition old_atr16 : expr := eaddz old_atr 16.
Definition old_argv1w : expr := EMd M_MUL (EAlu ALU_SLTU (ELit 1) (EVar V_ARGC)) old_str1.
Definition OLD_W8_HI : Z := 0xFFFFFFFFFE7.
Definition NEW_W8_HI : Z := 0xFFFFFFFFFC3.
Definition OLD_STK : Z := 8388608.

Definition rl (e : expr) : expr :=
  if expr_eqb e old_str0 then e_str0
  else if expr_eqb e old_str1 then e_str1
  else if expr_eqb e old_atr then e_atrandom
  else if expr_eqb e old_atr16 then eaddz e_atrandom 16
  else if expr_eqb e old_argv1w then e_argv1w
  else e.

Definition atr_base : expr := fst (split_lit old_atr).
Definition OLD_ATR_OFF : Z := snd (split_lit old_atr).
Definition NEW_ATR_OFF : Z := snd (split_lit e_atrandom).

                                                             
Definition rla (a : saddr) : saddr :=
  match a with
  | SA b o => if (expr_eqb b atr_base && Z.leb OLD_ATR_OFF o)%bool then SA b (o - OLD_ATR_OFF + NEW_ATR_OFF)
              else SA (rl b) o
  end.

Definition is_aux_base (b : expr) : bool := expr_eqb b (fst e_auxb).
Definition old_aux_slot (o : Z) : bool := (Z.leb (snd e_auxb) o && Z.ltb o (snd e_auxb + 160))%bool.

                                               
Definition stk_len (n : expr) : expr :=
  match n with ELit l => ELit (l - (OLD_STK - STKW)) | _ => n end.
Definition is_stk_lo (a : saddr) : bool := (expr_eqb (a_base a) e_sp0 && Z.eqb (a_off a) (- OLD_STK))%bool.

Definition rl_fact (A : atable) (K : kentry) : kentry :=
  match K with
  | KWord (SA b o) w v =>
      if (is_aux_base b && old_aux_slot o)%bool
      then nth (Z.to_nat ((o - snd e_auxb) / 8)) (auxv_kn false A) K
      else KWord (rla (SA b o)) w (rl v)
  | KBlob a n k => KBlob (rla a) (rl n) k
  | KZero a n => if is_stk_lo a then KZero (SA e_sp0 (- STKW)) (stk_len n) else KZero (rla a) (rl n)
  | KWr a n => if is_stk_lo a then KWr (SA e_sp0 (- STKW)) (stk_len n) else KWr (rla a) (rl n)
  | KFill a n c => KFill (rla a) (rl n) c
  | KUnk a n => KUnk (rla a) (rl n)
  | KDisj a1 n1 a2 n2 => KDisj (rla a1) (rl n1) (rla a2) (rl n2)
  | KAlign e m => KAlign (rl e) m
  | KRange e lo hi =>
      if (expr_eqb e e_atr8 && Z.eqb hi OLD_W8_HI)%bool then KRange e lo NEW_W8_HI
      else if (expr_eqb e (EVar V_W) && Z.eqb lo 0 && Z.eqb hi 0x445f8)%bool then KRange e 0 5
      else KRange (rl e) lo hi
  | KImg lo hi => KImg lo hi
  end.

                                                                                                         
Definition aux_new (r : bool) (A : atable) : list kentry := skipn 20 (auxv_kn r A).

Definition relayout_kn (r : bool) (A : atable) (k : list kentry) : list kentry :=
  map (rl_fact A) k ++ KRange e_str0 STR_LO STR_HI :: aux_new r A.

Definition relayout (r : bool) (A : atable) (cs : acs) : acs :=
  let ss := a_ss cs in
  with_ss cs (mk_ss (s_pc ss) (map rl (s_regs ss)) (relayout_kn r A (s_know ss)) (s_next ss)).

Definition relayout_hs (r : bool) (A : atable) (HS : nat -> option acs) (h : nat) : option acs :=
  match HS h with Some cs => Some (relayout r A cs) | None => None end.

End ARL.
