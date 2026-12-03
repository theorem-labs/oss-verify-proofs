                                                                                                                   
                                                                                                                                                                                                                             
                                                                                                                   
                        
                                                                                                                    
                                                                                                               
                                                                                                                    
                                                                                                             
                                                                                                   
                                                                                                             
                                                                                                                 
                                                                              
                                                                                              
                                                                               
                                                                                                                 
                                                                                                                
                                                                                                                    
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

                                                            
Definition oids (o : option (N * ablk3)) : list N := match o with Some (i, _) => [i] | None => [] end.
Definition oval (o : option (N * ablk3)) : Z := match o with Some (_, k) => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr k | None => 0 end.
Definition oslot (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (o : option (N * ablk3)) : Prop :=
  match o with Some (i, k) => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA bl LBL i = Some k | None => True end.


                                             
Definition ofrees (oP oH oR oW : option (N * ablk3)) (iS : N) : list N := oids oP ++ oids oH ++ oids oR ++ oids oW ++ [iS].


                                     
